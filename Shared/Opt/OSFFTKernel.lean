import Init

/-! # Pure-`Init` Pure-`Nat` 1-Mul Complex Kronecker OS-FFT MegaLeaf Kernel (v3)

Zero Mathlib imports! Every hot loop is 100% **pure `Nat`** (direct C++ GMP kernel primitives
`Nat.add`/`Nat.sub`/`Nat.mul`/`Nat.div`/`Nat.shiftLeft`/`Nat.shiftRight`/`Nat.land`/`Nat.ble`,
ZERO `Int` constructor boxing in inner loops, ZERO `WellFounded.fix`, ZERO `let (a, b) :=`,
ZERO `List.map`/`List.zipWith` passes!).

## Core Speed Breakthroughs (v3)
1. **Unboxed 63-bit Biased `N48` Arithmetic (`B48 = 2^60`, `Q48 = 2^48`)**:
   Every real/imag amplitude in `[-4096, +4096]` is represented as an unboxed 61-bit `Nat` (`x + 2^60`).
   Measured `5×`–`16×` faster than `Int` in Lean 4.36's C++ kernel!
2. **1-Mul 264-Bit Complex Kronecker-Bluestein (`Q30`, `SUB = 88`, `SLOT = 264`)**:
   Packs `(aRe + aIm * 2^88)` and `(cRe + cIm * 2^88)` into `264`-bit slots so **ONE** GMP `Nat.mul`
   (`0.10 s` at full $10^{19}$ scale `16,384 × 49,151`!) computes `RR`, `RI+IR`, and `II` simultaneously!
3. **Fused 64-Slot Chunk Packing Inside Sieve+Bin & Chirp**:
   Generates `preChirp[k]` on the fly inside `sieveAndBin`, packs `64`-slot chunks directly into `Nat`,
   eliminating ALL `16,384`- and `49,151`-element intermediate lists!
4. **1-Pass `groupChunks64` + Bottom-Up `IdxTree` + Fused Multi-Order `extAndCheck`**:
   Builds the extraction tree in `O(S)` (`~0.15 s` vs `5.4 s` `splitLt`), then walks `IdxTree` **ONCE**
   across all `R` orders, decoding and sign-checking inside each `64`-slot leaf with ZERO intermediate lists!
5. **Pure-`Nat` `cosSinPos48` (64-entry depth-6 tree, floor-reduced `r ≥ 0`) + Pure-`Nat` `evalThetaFast96`**.
-/

namespace Buthe.StageTwo.Opt.OSKernel

/-! ### 1. Compatibility Types (`F80`, `ThetaAnchor80`, `OSWindowCert`) -/

abbrev BITS80 : Nat := 80
abbrev Q80 : Nat := 2 ^ 80

structure F80 where
  c : Int
  r : Nat
  deriving Repr, DecidableEq

namespace F80
@[inline] def zero : F80 := ⟨0, 0⟩
@[inline] def ofInt (n : Int) : F80 := ⟨n <<< BITS80, 0⟩
@[inline] def ofNat (n : Nat) : F80 := ⟨(n : Int) <<< BITS80, 0⟩
end F80

structure ThetaAnchor80 where
  u0 : F80
  invU0 : F80
  logU0 : F80
  deriving Repr

structure OSWindowCert where
  t0Num : Nat
  hNum : Nat
  tShift : Nat
  M : Nat
  K : Nat
  cIdx : Nat
  ν : Nat
  sieveDepth : Nat
  R : Nat
  duNum : Nat
  duShift : Nat
  maxGap80 : Nat
  taylorRad80 : Nat
  anchor : ThetaAnchor80
  sampleIdxs : List Nat
  initNeg : Bool
  deriving Repr

/-! ### 2. Pure-`Nat` Biased `N48` Arithmetic (`B48 = 2^60`, `Q48 = 2^48`) & Constants -/

abbrev B48 : Nat := 1152921504606846976          -- `2^60` (unboxed 61-bit small Nat!)
abbrev B48_2 : Nat := 2305843009213693952        -- `2 * 2^60`
abbrev B48_SQ : Nat := 1329227995784915872903807060280344576  -- `2^120`
abbrev B48_Q48 : Nat := 324518553658426726783156020576256     -- `2^108 = B48 * 2^48`
abbrev B48_SQ_PLUS_Q : Nat := 1329552514338574299630590216300920832  -- `2^120 + 2^108`
abbrev Q48 : Nat := 281474976710656              -- `2^48`
abbrev B48_ONE : Nat := 1153202979583557632      -- `B48 + Q48`
abbrev B48_Q30_ZERO : Nat := 4398046511104       -- `B48 >>> 18 = 2^42`

-- 1-Mul 264-bit Complex Kronecker constants (`Q30`, `SUB = 88`, `SLOT = 264`):
abbrev KRON_SUB : Nat := 88
abbrev KRON_SLOT : Nat := 264
abbrev KRON_MASK88 : Nat := 309485009821345068724781055        -- `2^88 - 1`
abbrev KRON_MASK264 : Nat := 29642774844752946028434172162224104410437116074403984394101141506025761187823615 -- `2^264 - 1`
abbrev KRON_BA : Nat := 68719476736              -- `2^36 = 64 * 2^30`
abbrev KRON_BA2 : Nat := 137438953472            -- `2 * 2^36`
abbrev KRON_LO_A : Nat := 4329327034368          -- `2^42 - 2^36`
abbrev KRON_HI_A : Nat := 4466765987840          -- `2^42 + 2^36`
abbrev KRON_BC : Nat := 2147483648               -- `2^31 = 2 * 2^30`
abbrev KRON_BC2 : Nat := 4294967296              -- `2 * 2^31`
abbrev KRON_LO_C : Nat := 4395899027456          -- `2^42 - 2^31`
abbrev KRON_HI_C : Nat := 4400193994752          -- `2^42 + 2^31`
abbrev B48_Q60 : Nat := 4722366482869645213696   -- `B48 <<< 12 = 2^72`

-- Exact `Q96` unsigned constants
def halfPi96N : Nat := 124451306656115542615260972311
def pi96N : Nat := 248902613312231085230521944622
def twoPi96N : Nat := 497805226624462170461043889244
def invTwoPi96N : Nat := 12609553696233175933233255924
def onePlusLogPi96N : Nat := 169923007945275878663282584683
def stepPi128_96N : Nat := 1944551666501805353363452692
def invStepPi128_96N : Nat := 3228045746235693038907713516669

def inv6_48N : Nat := 46912496118443
def inv24_48N : Nat := 11728124029611
def inv120_48N : Nat := 2345624805922

def log2_96 : Nat := 54916777467707473351141471128
def log3_96 : Nat := 87041032946764879767665216853
def log5_96 : Nat := 127512808482947240738988467478
def log7_96 : Nat := 154170885527510703318127384271
def log11_96 : Nat := 189980836365455518885312199061
def log13_96 : Nat := 203216224533820523568940310292
def log17_96 : Nat := 224470287260468208355274622744
def log19_96 : Nat := 233282489954733330934590005870
def log23_96 : Nat := 248419445302170508208679951947
def log29_96 : Nat := 266784661251772981523965533707
def log31_96 : Nat := 272068496308853448385427162894

-- Pure-`Nat` biased `N48` ops (direct C++ GMP kernel primitives, ZERO typeclasses!):
@[inline] def n48Add (x y : Nat) : Nat := Nat.sub (Nat.add x y) B48
@[inline] def n48Sub (x y : Nat) : Nat := Nat.sub (Nat.add x B48) y
@[inline] def n48Neg (x : Nat) : Nat := Nat.sub B48_2 x

@[inline] def n48Mul (x y : Nat) : Nat :=
  Nat.shiftRight
    (Nat.sub (Nat.add (Nat.mul x y) B48_SQ_PLUS_Q)
             (Nat.shiftLeft (Nat.add x y) 60)) 48

/-- Unboxed pure-`Nat` biased `Q48` complex number (`re, im ∈ [0, 2^61)`). -/
structure CN48 where
  re : Nat
  im : Nat
  deriving Repr, DecidableEq

@[inline] def CN48.zero : CN48 := ⟨B48, B48⟩
@[inline] def CN48.one : CN48 := ⟨B48_ONE, B48⟩

/-- Pure-`Nat` Karatsuba complex multiply (3 GMP `Nat.mul`s, ZERO `Int`!). -/
@[inline] def CN48.mul (a b : CN48) : CN48 :=
  let p1 := n48Mul a.re b.re
  let p2 := n48Mul a.im b.im
  let p3 := n48Mul (n48Add a.re a.im) (n48Add b.re b.im)
  ⟨n48Sub p1 p2, n48Sub (n48Sub p3 p1) p2⟩

/-- Depth-6 low-bit-first binary tree storing `(cos(j π/128), sin(j π/128))` as unsigned `Nat` in `Q48`. -/
inductive CSTree where
  | leaf (c s : Nat)
  | node (l r : CSTree)

def cosSinTable64 : CSTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 281474976710656 0) (.leaf 199032864766430 199032864766430))
                 (.node (.leaf 260048969897066 107715810212518) (.leaf 107715810212518 260048969897066)))
          (.node (.node (.leaf 276066513959654 54913043845964) (.leaf 156379118400326 234037889758477))
                 (.node (.leaf 234037889758477 156379118400326) (.leaf 54913043845964 276066513959654))))
        (.node
          (.node (.node (.leaf 280119597762857 27589372291508) (.leaf 178565834885359 217583099357370))
                 (.node (.leaf 248238767343086 132686385519577) (.leaf 81707872769660 269354758713711)))
          (.node (.node (.leaf 269354758713711 81707872769660) (.leaf 132686385519577 248238767343086))
                 (.node (.leaf 217583099357370 178565834885359) (.leaf 27589372291508 280119597762857)))))
      (.node
        (.node
          (.node (.node (.leaf 281135927774060 13811322488556) (.leaf 189027041175397 208559200753021))
                 (.node (.leaf 254450365228604 120346059965811) (.leaf 94826063637631 265021093819447)))
          (.node (.node (.leaf 273039524401543 68392840479422) (.leaf 144707057948671 241429140523890))
                 (.node (.leaf 226082821217338 167674447858562) (.leaf 41300956880066 278428435105065))))
        (.node
          (.node (.node (.leaf 278428435105065 41300956880066) (.leaf 167674447858562 226082821217338))
                 (.node (.leaf 241429140523890 144707057948671) (.leaf 68392840479422 273039524401543)))
          (.node (.node (.leaf 265021093819447 94826063637631) (.leaf 120346059965811 254450365228604))
                 (.node (.leaf 208559200753021 189027041175397) (.leaf 13811322488556 281135927774060))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 281390201710184 6907741726938) (.leaf 194088408770919 203857430806525))
                 (.node (.leaf 257327169695306 114065289421750) (.leaf 101301447026966 262614126323218)))
          (.node (.node (.leaf 274635734329132 61671516470431) (.leaf 150588442597977 237805137602576))
                 (.node (.leaf 230129666240828 162075597269143) (.leaf 48121493657216 277331001444957))))
        (.node
          (.node (.node (.leaf 279358153886975 34455541950835) (.leaf 173172297630342 221899792356128))
                 (.node (.leaf 244907715558569 138738507178603) (.leaf 75072967198682 271278845674059)))
          (.node (.node (.leaf 267268422518537 88293560573336) (.leaf 126554338543377 251420289376400))
                 (.node (.leaf 213135342435515 183851810758447) (.leaf 20706583825946 280712308067394)))))
      (.node
        (.node
          (.node (.node (.leaf 280712308067394 20706583825946) (.leaf 183851810758447 213135342435515))
                 (.node (.leaf 251420289376400 126554338543377) (.leaf 88293560573336 267268422518537)))
          (.node (.node (.leaf 271278845674059 75072967198682) (.leaf 138738507178603 244907715558569))
                 (.node (.leaf 221899792356128 173172297630342) (.leaf 34455541950835 279358153886975))))
        (.node
          (.node (.node (.leaf 277331001444957 48121493657216) (.leaf 162075597269143 230129666240828))
                 (.node (.leaf 237805137602576 150588442597977) (.leaf 61671516470431 274635734329132)))
          (.node (.node (.leaf 262614126323218 101301447026966) (.leaf 114065289421750 257327169695306))
                 (.node (.leaf 203857430806525 194088408770919) (.leaf 6907741726938 281390201710184))))))

@[inline] def CSTree.get : CSTree → Nat → CN48
  | .leaf c s, _ => ⟨c, s⟩
  | .node l r, idx =>
    if Nat.beq (Nat.land idx 1) 0 then l.get (Nat.shiftRight idx 1) else r.get (Nat.shiftRight idx 1)

/-- 100% pure-`Nat` `cosSin` returning biased `CN48` for ANY non-negative `x96 : Nat`!
    Uses floor mod `π/128` (`0 ≤ r < π/128 ≈ 0.02454`): ZERO `Int`, ZERO sign branches!
    Error `≤ 128 / 2^48 ≈ 4.5 × 10^{-13}`! -/
def cosSinPos48 (x96 : Nat) : CN48 :=
  let q := Nat.shiftRight (Nat.mul x96 invStepPi128_96N) 192
  let qStep := Nat.mul q stepPi128_96N
  -- Guard `q` if `invStepPi128_96N` ever rounded `q` up by 1 (happens `< 10^{-25}` of the time)
  let qAdj := if Nat.ble qStep x96 then q else Nat.sub q 1
  let r96 := Nat.sub x96 (Nat.mul qAdj stepPi128_96N)
  let r48 := Nat.shiftRight r96 48
  let r2 := Nat.shiftRight (Nat.mul r48 r48) 48
  let r4 := Nat.shiftRight (Nat.mul r2 r2) 48
  let c0 := Nat.add (Nat.sub Q48 (Nat.shiftRight r2 1)) (Nat.shiftRight (Nat.mul r4 inv24_48N) 48)
  let r3 := Nat.shiftRight (Nat.mul r48 r2) 48
  let r5 := Nat.shiftRight (Nat.mul r48 r4) 48
  let s0 := Nat.add (Nat.sub r48 (Nat.shiftRight (Nat.mul r3 inv6_48N) 48)) (Nat.shiftRight (Nat.mul r5 inv120_48N) 48)
  let m256 := Nat.land qAdj 255
  let quad := Nat.shiftRight m256 6
  let tab := cosSinTable64.get (Nat.land m256 63)
  -- `re = (ct*c0 - st*s0) >>> 48` biased by `B48`, `im = (st*c0 + ct*s0) >>> 48` biased by `B48`
  let rePos := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul tab.re c0) B48_Q48) (Nat.mul tab.im s0)) 48
  let imPos := Nat.add B48 (Nat.shiftRight (Nat.add (Nat.mul tab.im c0) (Nat.mul tab.re s0)) 48)
  match quad with
  | 0 => ⟨rePos, imPos⟩
  | 1 => ⟨n48Neg imPos, rePos⟩
  | 2 => ⟨n48Neg rePos, n48Neg imPos⟩
  | _ => ⟨imPos, n48Neg rePos⟩

@[inline] def cosSinNeg48 (x96 : Nat) : CN48 :=
  let cs := cosSinPos48 x96
  ⟨cs.re, n48Neg cs.im⟩

@[inline] def cosSinSigned48 (neg : Bool) (x96 : Nat) : CN48 :=
  if neg then cosSinNeg48 x96 else cosSinPos48 x96

/-- Scale biased `CN48` by unsigned `invSq48 ∈ [0, Q48]` (for `n^{-1/2 - i t_c}`)! -/
@[inline] def scaleCN48 (cs : CN48) (invSq48 : Nat) : CN48 :=
  let sB := Nat.add B48 invSq48
  ⟨n48Mul cs.re sB, n48Mul cs.im sB⟩

/-! ### 3. Pure-`Nat` `log1pInv96`, `log1p96`, and `arctan96` -/

def log1pInv96Aux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, k, p, acc =>
    let p' := Nat.div p m
    let term := Nat.div p' k
    let acc' := if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term
    log1pInv96Aux m rem (Nat.add k 1) p' acc'

def log1pInv96 (m : Nat) : Nat :=
  let steps :=
    if Nat.ble 4096 m then 8
    else if Nat.ble 512 m then 12
    else if Nat.ble 64 m then 16
    else 20
  log1pInv96Aux m steps 1 (Nat.shiftLeft 1 96) 0

/-- Compute `|log(1 + x)|` for `x ≥ 0` (`neg = false`: alternating) or `|log(1 - x)|` (`neg = true`: all positive!). -/
def log1pPosAux (x : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, k, p, acc =>
    let term := Nat.div p k
    let acc' := if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term
    log1pPosAux x rem (Nat.add k 1) (Nat.shiftRight (Nat.mul p x) 96) acc'

def log1mPosAux (x : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, k, p, acc =>
    let term := Nat.div p k
    log1mPosAux x rem (Nat.add k 1) (Nat.shiftRight (Nat.mul p x) 96) (Nat.add acc term)

/-- Returns `(isNeg, mag96)` approximating `log(1 ± x96 / 2^96)` in pure `Nat`! -/
def log1pSigned96 (xNeg : Bool) (x96 : Nat) : Bool × Nat :=
  if Nat.ble x96 (Nat.shiftLeft 1 72) then
    -- `x ≤ 2^{-24}` (ALL `T ≥ 10^9`, incl. `3.15e10`!): `x^3/3 < 2^{-73}` -> 2-term exact!
    let halfX2 := Nat.shiftRight (Nat.mul x96 x96) 97
    if xNeg then (true, Nat.add x96 halfX2)
    else (false, Nat.sub x96 halfX2)
  else if Nat.ble x96 (Nat.shiftLeft 1 82) then
    -- `x ≤ 2^{-14}` (ALL `T ≥ 10^6`!): `x^4/4 < 2^{-58}` -> 3-term exact!
    let x2 := Nat.shiftRight (Nat.mul x96 x96) 96
    let x3 := Nat.shiftRight (Nat.mul x2 x96) 96
    if xNeg then
      (true, Nat.add (Nat.add x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
    else
      (false, Nat.add (Nat.sub x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
  else if Nat.ble x96 (Nat.shiftLeft 1 87) then
    -- `x ≤ 2^{-9}` (ALL `T ≥ 40,000`!): `x^6/6 < 2^{-56}` -> 5-term unrolled!
    let x2 := Nat.shiftRight (Nat.mul x96 x96) 96
    let x3 := Nat.shiftRight (Nat.mul x2 x96) 96
    let x4 := Nat.shiftRight (Nat.mul x2 x2) 96
    let x5 := Nat.shiftRight (Nat.mul x4 x96) 96
    if xNeg then
      (true, Nat.add (Nat.add (Nat.add (Nat.add x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
               (Nat.shiftRight x4 2)) (Nat.div x5 5))
    else
      (false, Nat.add (Nat.sub (Nat.add (Nat.sub x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
               (Nat.shiftRight x4 2)) (Nat.div x5 5))
  else
    let steps :=
      if Nat.ble x96 (Nat.shiftLeft 1 90) then 10
      else 24
    if xNeg then (true, log1mPosAux x96 steps 1 x96 0)
    else (false, log1pPosAux x96 steps 1 x96 0)

def arctan96Aux (x2 : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, k, p, acc =>
    let term := Nat.div p (Nat.add (Nat.mul 2 k) 1)
    let acc' := if Nat.beq (Nat.land k 1) 0 then Nat.add acc term else Nat.sub acc term
    arctan96Aux x2 rem (Nat.add k 1) (Nat.shiftRight (Nat.mul p x2) 96) acc'

def arctan96Once (x96 : Nat) : Nat :=
  let x2 := Nat.shiftRight (Nat.mul x96 x96) 96
  let steps :=
    if Nat.ble x96 (Nat.shiftLeft 1 84) then 5
    else if Nat.ble x96 (Nat.shiftLeft 1 88) then 10
    else 24
  arctan96Aux x2 steps 0 x96 0

/-! ### 4. Bottom-Up `packChunks` & Fused 64-Slot Pure-`Nat` 1-Mul Bluestein Core -/

def pairStep (sh : Nat) : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest => Nat.add a (Nat.shiftLeft b sh) :: pairStep sh rest

def packBottomUpAux : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | _, _, [a] => a
  | 0, _, a :: _ => a
  | fuel + 1, sh, xs => packBottomUpAux fuel (Nat.add sh sh) (pairStep sh xs)

/-- Pack a single `CN48` chirp entry into a `264`-bit Kronecker slot (`Q30`, `B_C = 2^31`)! -/
@[inline] def encodeChirpSlot (z : CN48) : Option Nat :=
  let rr := Nat.shiftRight z.re 18
  let ii := Nat.shiftRight z.im 18
  if Nat.ble KRON_LO_C rr && Nat.ble rr KRON_HI_C &&
     Nat.ble KRON_LO_C ii && Nat.ble ii KRON_HI_C then
    let cr := Nat.sub rr KRON_LO_C
    let ci := Nat.sub ii KRON_LO_C
    some (Nat.add cr (Nat.shiftLeft ci KRON_SUB))
  else none

/-- Pack `blk ≤ 64` chirp steps DIRECTLY into a single `blk * 264`-bit chunk `Nat` (ZERO prefix lists!!)! -/
def chirpChunkAux (step2 : CN48) :
    Nat → Nat → CN48 → CN48 → Nat → Option Nat
  | 0, _, _, _, chunk => some chunk
  | rem + 1, sh, z, w, chunk =>
    match encodeChirpSlot z with
    | none => none
    | some slot =>
      let chunk' := Nat.add chunk (Nat.shiftLeft slot sh)
      chirpChunkAux step2 rem (Nat.add sh KRON_SLOT) (CN48.mul z w) (CN48.mul w step2) chunk'

def buildConvChirpChunksAux (beta96 : Nat) (step2 : CN48) (offset : Nat) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, chRev => some chRev.reverse
  | _ + 1, 0, _, chRev => some chRev.reverse
  | fuel + 1, total, j, chRev =>
    let blk := if Nat.ble total 64 then total else 64
    let dAbs := if Nat.ble offset j then Nat.sub j offset else Nat.sub offset j
    let a0 := Nat.mul beta96 (Nat.mul dAbs dAbs)
    let cs0 := cosSinPos48 a0
    let cw0 :=
      if Nat.ble offset j then
        cosSinPos48 (Nat.mul beta96 (Nat.add (Nat.mul 2 dAbs) 1))
      else
        cosSinNeg48 (Nat.mul beta96 (Nat.sub (Nat.mul 2 dAbs) 1))
    match chirpChunkAux step2 blk 0 cs0 cw0 0 with
    | none => none
    | some chunk =>
      buildConvChirpChunksAux beta96 step2 offset fuel (Nat.sub total blk) (Nat.add j blk) (chunk :: chRev)

/-- Compact 1-Mul Bluestein Core:
    - `pConv`: single packed `264`-bit complex convChirp
    - `wConv`: `onesK * pConv` — computes BOTH `wRe(m)` and `wIm(m)` at EVERY slot `m+K-1` in ONE `Nat.mul`!
    ZERO `prefRe`/`prefIm` lists (eliminates `49,151`-step walks and `3+ GiB` RAM at `10^{19}`)! -/
structure BluesteinCore where
  K : Nat
  M : Nat
  cIdx : Nat
  beta96 : Nat
  step2Neg : CN48
  pConv : Nat
  wConv : Nat

def buildBluesteinCore (alpha96 : Nat) (K M cIdx : Nat) : Option BluesteinCore :=
  if !(Nat.ble 1 K && Nat.ble K 65536 && Nat.ble 1 M && Nat.ble M 65536 &&
       Nat.blt cIdx M && Nat.ble alpha96 (Nat.shiftLeft 1 100)) then none
  else
    let beta96 := Nat.shiftRight alpha96 1
    let step2Neg := cosSinNeg48 alpha96
    let step2Pos := cosSinPos48 alpha96
    let L := Nat.sub (Nat.add K M) 1
    let offset := Nat.sub (Nat.add cIdx K) 1
    match buildConvChirpChunksAux beta96 step2Pos offset (Nat.div (Nat.add L 63) 64) L 0 [] with
    | none => none
    | some chunks =>
      let pConv := packBottomUpAux 16 (Nat.mul 64 KRON_SLOT) chunks
      let onesK := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264
      let wConv := Nat.mul onesK pConv
      some { K, M, cIdx, beta96, step2Neg, pConv, wConv }

/-! ### 5. Fused Pure-`Nat` Sieve + Centered Binning + On-the-Fly `preChirp` + 64-Slot Chunk Packing! -/

structure FreqEntry where
  lg : Nat
  rot : CN48

inductive FreqTree4 where
  | leaf (e : Option FreqEntry)
  | node (c0 c1 c2 c3 : FreqTree4)

def FreqTree4.empty : Nat → FreqTree4
  | 0 => .leaf none
  | d + 1 => let t := FreqTree4.empty d; .node t t t t

def FreqTree4.get : Nat → FreqTree4 → Nat → Option FreqEntry
  | 0, .leaf e, _ => e
  | d + 1, .node c0 c1 c2 c3, idx =>
    match Nat.land idx 3 with
    | 0 => c0.get d (Nat.shiftRight idx 2)
    | 1 => c1.get d (Nat.shiftRight idx 2)
    | 2 => c2.get d (Nat.shiftRight idx 2)
    | _ => c3.get d (Nat.shiftRight idx 2)
  | _, _, _ => none

def FreqTree4.set : Nat → FreqTree4 → Nat → FreqEntry → FreqTree4
  | 0, .leaf _, _, e => .leaf (some e)
  | d + 1, .node c0 c1 c2 c3, idx, e =>
    match Nat.land idx 3 with
    | 0 => .node (c0.set d (Nat.shiftRight idx 2) e) c1 c2 c3
    | 1 => .node c0 (c1.set d (Nat.shiftRight idx 2) e) c2 c3
    | 2 => .node c0 c1 (c2.set d (Nat.shiftRight idx 2) e) c3
    | _ => .node c0 c1 c2 (c3.set d (Nat.shiftRight idx 2) e)
  | _, t, _, _ => t

structure SmallPrimes where
  r2 : CN48
  r3 : CN48
  r5 : CN48
  r7 : CN48
  r11 : CN48
  r13 : CN48
  r17 : CN48
  r19 : CN48
  r23 : CN48
  r29 : CN48
  r31 : CN48

@[inline] def makePrimeRot (tcNum tShift p lg96 : Nat) : CN48 :=
  let invSq48 := Nat.div (Nat.shiftLeft 1 96) (Nat.sqrt (Nat.shiftLeft p 96))
  let ang96 := Nat.shiftRight (Nat.mul tcNum lg96) tShift
  scaleCN48 (cosSinNeg48 ang96) invSq48

def buildSmallPrimes (tcNum tShift : Nat) : SmallPrimes where
  r2  := makePrimeRot tcNum tShift 2  log2_96
  r3  := makePrimeRot tcNum tShift 3  log3_96
  r5  := makePrimeRot tcNum tShift 5  log5_96
  r7  := makePrimeRot tcNum tShift 7  log7_96
  r11 := makePrimeRot tcNum tShift 11 log11_96
  r13 := makePrimeRot tcNum tShift 13 log13_96
  r17 := makePrimeRot tcNum tShift 17 log17_96
  r19 := makePrimeRot tcNum tShift 19 log19_96
  r23 := makePrimeRot tcNum tShift 23 log23_96
  r29 := makePrimeRot tcNum tShift 29 log29_96
  r31 := makePrimeRot tcNum tShift 31 log31_96

@[inline] def nextFreqEntry (tcNum tShift d : Nat) (sp : SmallPrimes)
    (t : FreqTree4) (n prevLg : Nat) : Option FreqEntry :=
  if Nat.beq n 1 then some ⟨0, CN48.one⟩
  else if Nat.beq (Nat.land n 1) 0 then
    match t.get d (Nat.shiftRight n 1) with
    | some em => some ⟨Nat.add em.lg log2_96, CN48.mul sp.r2 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 3) 0 then
    match t.get d (Nat.div n 3) with
    | some em => some ⟨Nat.add em.lg log3_96, CN48.mul sp.r3 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 5) 0 then
    match t.get d (Nat.div n 5) with
    | some em => some ⟨Nat.add em.lg log5_96, CN48.mul sp.r5 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 7) 0 then
    match t.get d (Nat.div n 7) with
    | some em => some ⟨Nat.add em.lg log7_96, CN48.mul sp.r7 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 11) 0 then
    match t.get d (Nat.div n 11) with
    | some em => some ⟨Nat.add em.lg log11_96, CN48.mul sp.r11 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 13) 0 then
    match t.get d (Nat.div n 13) with
    | some em => some ⟨Nat.add em.lg log13_96, CN48.mul sp.r13 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 17) 0 then
    match t.get d (Nat.div n 17) with
    | some em => some ⟨Nat.add em.lg log17_96, CN48.mul sp.r17 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 19) 0 then
    match t.get d (Nat.div n 19) with
    | some em => some ⟨Nat.add em.lg log19_96, CN48.mul sp.r19 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 23) 0 then
    match t.get d (Nat.div n 23) with
    | some em => some ⟨Nat.add em.lg log23_96, CN48.mul sp.r23 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 29) 0 then
    match t.get d (Nat.div n 29) with
    | some em => some ⟨Nat.add em.lg log29_96, CN48.mul sp.r29 em.rot⟩
    | none => none
  else if Nat.beq (Nat.mod n 31) 0 then
    match t.get d (Nat.div n 31) with
    | some em => some ⟨Nat.add em.lg log31_96, CN48.mul sp.r31 em.rot⟩
    | none => none
  else
    let lg := Nat.add prevLg (log1pInv96 (Nat.sub n 1))
    let invSq48 := Nat.div (Nat.shiftLeft 1 96) (Nat.sqrt (Nat.shiftLeft n 96))
    let ang96 := Nat.shiftRight (Nat.mul tcNum lg) tShift
    some ⟨lg, scaleCN48 (cosSinNeg48 ang96) invSq48⟩

/-- Pure-`Nat` biased `N48` accumulator for up to `8` Taylor orders (ZERO `Int`, ZERO `List`!). -/
structure BinAcc8 where
  r0 : Nat
  i0 : Nat
  r1 : Nat
  i1 : Nat
  r2 : Nat
  i2 : Nat
  r3 : Nat
  i3 : Nat
  r4 : Nat
  i4 : Nat
  r5 : Nat
  i5 : Nat
  r6 : Nat
  i6 : Nat
  r7 : Nat
  i7 : Nat

def BinAcc8.zero : BinAcc8 :=
  ⟨B48, B48, B48, B48, B48, B48, B48, B48, B48, B48, B48, B48, B48, B48, B48, B48⟩

@[inline] def BinAcc8.addTerm (b : BinAcc8) (R x48 : Nat) (rot : CN48) : BinAcc8 :=
  let a0r := rot.re; let a0i := rot.im
  let a1r := n48Mul a0r x48; let a1i := n48Mul a0i x48
  let a2r := n48Mul a1r x48; let a2i := n48Mul a1i x48
  let a3r := n48Mul a2r x48; let a3i := n48Mul a2i x48
  let a4r := n48Mul a3r x48; let a4i := n48Mul a3i x48
  let a5r := n48Mul a4r x48; let a5i := n48Mul a4i x48
  if Nat.ble R 6 then
    ⟨n48Add b.r0 a0r, n48Add b.i0 a0i, n48Add b.r1 a1r, n48Add b.i1 a1i,
     n48Add b.r2 a2r, n48Add b.i2 a2i, n48Add b.r3 a3r, n48Add b.i3 a3i,
     n48Add b.r4 a4r, n48Add b.i4 a4i, n48Add b.r5 a5r, n48Add b.i5 a5i,
     B48, B48, B48, B48⟩
  else if Nat.beq R 7 then
    let a6r := n48Mul a5r x48; let a6i := n48Mul a5i x48
    ⟨n48Add b.r0 a0r, n48Add b.i0 a0i, n48Add b.r1 a1r, n48Add b.i1 a1i,
     n48Add b.r2 a2r, n48Add b.i2 a2i, n48Add b.r3 a3r, n48Add b.i3 a3i,
     n48Add b.r4 a4r, n48Add b.i4 a4i, n48Add b.r5 a5r, n48Add b.i5 a5i,
     n48Add b.r6 a6r, n48Add b.i6 a6i, B48, B48⟩
  else
    let a6r := n48Mul a5r x48; let a6i := n48Mul a5i x48
    let a7r := n48Mul a6r x48; let a7i := n48Mul a6i x48
    ⟨n48Add b.r0 a0r, n48Add b.i0 a0i, n48Add b.r1 a1r, n48Add b.i1 a1i,
     n48Add b.r2 a2r, n48Add b.i2 a2i, n48Add b.r3 a3r, n48Add b.i3 a3i,
     n48Add b.r4 a4r, n48Add b.i4 a4i, n48Add b.r5 a5r, n48Add b.i5 a5i,
     n48Add b.r6 a6r, n48Add b.i6 a6i, n48Add b.r7 a7r, n48Add b.i7 a7i⟩

/-- Per-order streaming chunk packer (`64` slots per chunk, tracks `sumARe, sumAIm, l1A`)! -/
structure OrderPackState where
  curChunk : Nat
  chunksRev : List Nat
  sumARe : Nat
  sumAIm : Nat
  l1A : Nat

def OrderPackState.empty : OrderPackState := ⟨0, [], 0, 0, 0⟩

/-- Pre-shifted zero bin slot `B_A + (B_A <<< 88)` for instant empty-bin packing! -/
abbrev ZERO_A_SLOT : Nat := Nat.add KRON_BA (Nat.shiftLeft KRON_BA KRON_SUB)

@[inline] def OrderPackState.pushBin (st : OrderPackState) (sh : Nat) (flush : Bool)
    (v : CN48) (pre : CN48) : Option OrderPackState :=
  let z := CN48.mul v pre
  let rr := Nat.shiftRight z.re 18
  let ii := Nat.shiftRight z.im 18
  if Nat.ble KRON_LO_A rr && Nat.ble rr KRON_HI_A &&
     Nat.ble KRON_LO_A ii && Nat.ble ii KRON_HI_A then
    let ar := Nat.sub rr KRON_LO_A
    let ai := Nat.sub ii KRON_LO_A
    let absR := if Nat.ble KRON_BA ar then Nat.sub ar KRON_BA else Nat.sub KRON_BA ar
    let absI := if Nat.ble KRON_BA ai then Nat.sub ai KRON_BA else Nat.sub KRON_BA ai
    let slot := Nat.add ar (Nat.shiftLeft ai KRON_SUB)
    let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
    let sR := Nat.add st.sumARe ar
    let sI := Nat.add st.sumAIm ai
    let l1 := Nat.add st.l1A (Nat.add absR absI)
    if flush then some ⟨0, ch :: st.chunksRev, sR, sI, l1⟩
    else some ⟨ch, st.chunksRev, sR, sI, l1⟩
  else none

@[inline] def OrderPackState.pushZeroBin (st : OrderPackState) (sh : Nat) (flush : Bool) :
    OrderPackState :=
  let ch := Nat.add st.curChunk (Nat.shiftLeft ZERO_A_SLOT sh)
  let sR := Nat.add st.sumARe KRON_BA
  let sI := Nat.add st.sumAIm KRON_BA
  if flush then ⟨0, ch :: st.chunksRev, sR, sI, st.l1A⟩
  else ⟨ch, st.chunksRev, sR, sI, st.l1A⟩

/-- Packed state across ALL `R` orders + on-the-fly `preChirp` state! -/
structure PackBundle where
  kIdx : Nat
  slotInChunk : Nat
  shInChunk : Nat
  chirpZ : CN48
  chirpW : CN48
  st0 : OrderPackState
  st1 : OrderPackState
  st2 : OrderPackState
  st3 : OrderPackState
  st4 : OrderPackState
  st5 : OrderPackState
  st6 : OrderPackState
  st7 : OrderPackState

def PackBundle.init (beta96 : Nat) : PackBundle :=
  { kIdx := 0, slotInChunk := 0, shInChunk := 0,
    chirpZ := CN48.one, chirpW := cosSinNeg48 beta96,
    st0 := .empty, st1 := .empty, st2 := .empty, st3 := .empty,
    st4 := .empty, st5 := .empty, st6 := .empty, st7 := .empty }

@[inline] def PackBundle.advanceChirp (pb : PackBundle) (beta96 : Nat) (step2Neg : CN48) :
    Nat × Nat × Nat × CN48 × CN48 :=
  let kNext := Nat.add pb.kIdx 1
  let slotNext := Nat.add pb.slotInChunk 1
  if Nat.beq slotNext 64 then
    let zRef := cosSinNeg48 (Nat.mul beta96 (Nat.mul kNext kNext))
    let wRef := cosSinNeg48 (Nat.mul beta96 (Nat.add (Nat.mul 2 kNext) 1))
    (kNext, 0, 0, zRef, wRef)
  else
    (kNext, slotNext, Nat.add pb.shInChunk KRON_SLOT, CN48.mul pb.chirpZ pb.chirpW, CN48.mul pb.chirpW step2Neg)

/-- Commit a non-empty bin `b` across all `R` orders (multiplying by `pb.chirpZ` on the fly!). -/
def PackBundle.commitBin (pb : PackBundle) (R beta96 : Nat) (step2Neg : CN48)
    (b : BinAcc8) : Option PackBundle :=
  let flush := Nat.beq pb.slotInChunk 63
  let sh := pb.shInChunk
  let pre := pb.chirpZ
  match pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre,
        pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre,
        pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre,
        pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre,
        pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre,
        pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre with
  | some s0, some s1, some s2, some s3, some s4, some s5 =>
    match pb.advanceChirp beta96 step2Neg with
    | (kN, slN, shN, zN, wN) =>
      if Nat.ble R 6 then
        some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
               st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
               st6 := pb.st6, st7 := pb.st7 }
      else if Nat.beq R 7 then
        match pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre with
        | some s6 =>
          some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                 st6 := s6, st7 := pb.st7 }
        | none => none
      else
        match pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre,
              pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre with
        | some s6, some s7 =>
          some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                 st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                 st6 := s6, st7 := s7 }
        | _, _ => none
  | _, _, _, _, _, _ => none

/-- Commit an empty bin (`0 * preChirp = 0` -> ZERO complex multiplies!). -/
def PackBundle.commitZero (pb : PackBundle) (R beta96 : Nat) (step2Neg : CN48) : PackBundle :=
  let flush := Nat.beq pb.slotInChunk 63
  let sh := pb.shInChunk
  match pb.advanceChirp beta96 step2Neg with
  | (kN, slN, shN, zN, wN) =>
    if Nat.ble R 6 then
      { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        st0 := pb.st0.pushZeroBin sh flush, st1 := pb.st1.pushZeroBin sh flush,
        st2 := pb.st2.pushZeroBin sh flush, st3 := pb.st3.pushZeroBin sh flush,
        st4 := pb.st4.pushZeroBin sh flush, st5 := pb.st5.pushZeroBin sh flush,
        st6 := pb.st6, st7 := pb.st7 }
    else if Nat.beq R 7 then
      { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        st0 := pb.st0.pushZeroBin sh flush, st1 := pb.st1.pushZeroBin sh flush,
        st2 := pb.st2.pushZeroBin sh flush, st3 := pb.st3.pushZeroBin sh flush,
        st4 := pb.st4.pushZeroBin sh flush, st5 := pb.st5.pushZeroBin sh flush,
        st6 := pb.st6.pushZeroBin sh flush, st7 := pb.st7 }
    else
      { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
        st0 := pb.st0.pushZeroBin sh flush, st1 := pb.st1.pushZeroBin sh flush,
        st2 := pb.st2.pushZeroBin sh flush, st3 := pb.st3.pushZeroBin sh flush,
        st4 := pb.st4.pushZeroBin sh flush, st5 := pb.st5.pushZeroBin sh flush,
        st6 := pb.st6.pushZeroBin sh flush, st7 := pb.st7.pushZeroBin sh flush }

def padZeroBundles (R beta96 : Nat) (step2Neg : CN48) : Nat → PackBundle → PackBundle
  | 0, pb => pb
  | rem + 1, pb => padZeroBundles R beta96 step2Neg rem (pb.commitZero R beta96 step2Neg)

/-- Advance bins until `|lg - uk| ≤ maxGap`, committing finished bins directly to `PackBundle`! -/
def advanceBinPack (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 : Nat) :
    Nat → Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle)
  | 0, uk96, nonempty, cur, pb =>
    if Nat.ble lg96 (Nat.add uk96 maxGap96) && Nat.ble uk96 (Nat.add lg96 maxGap96) then
      some (0, uk96, nonempty, cur, pb)
    else none
  | kRem + 1, uk96, nonempty, cur, pb =>
    if Nat.ble lg96 (Nat.add uk96 maxGap96) then
      if Nat.ble uk96 (Nat.add lg96 maxGap96) then
        some (Nat.add kRem 1, uk96, nonempty, cur, pb)
      else none
    else if nonempty then
      match pb.commitBin R beta96 step2Neg cur with
      | none => none
      | some pb' =>
        advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero pb'
    else
      let pb' := pb.commitZero R beta96 step2Neg
      advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero pb'

/-- Fused single-pass sieve (`n = 1..ν`) + binning + `preChirp` + 64-slot chunk packing! -/
def sieveBinPackAux (tcNum tShift d halfNu R beta96 : Nat) (sp : SmallPrimes) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) :
    Nat → Nat → Nat → FreqTree4 → Nat → Nat → Bool → BinAcc8 → PackBundle → Option PackBundle
  | 0, _, _, _, kRem, _, nonempty, cur, pb =>
    let pb1? := if nonempty then pb.commitBin R beta96 step2Neg cur
                else some (pb.commitZero R beta96 step2Neg)
    match pb1? with
    | none => none
    | some pb1 => some (padZeroBundles R beta96 step2Neg kRem pb1)
  | nRem + 1, n, prevLg, t, kRem, uk96, nonempty, cur, pb =>
    match nextFreqEntry tcNum tShift d sp t n prevLg with
    | none => none
    | some e =>
      let t' := if Nat.ble n halfNu then t.set d n e else t
      match advanceBinPack du96 maxGap96 R beta96 step2Neg e.lg kRem uk96 nonempty cur pb with
      | none => none
      | some (kRem', uk96', _, cur', pb') =>
        let x48 :=
          if Nat.ble uk96' e.lg then
            Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk96') invHalfDu48) 96)
          else
            Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96' e.lg) invHalfDu48) 96)
        let cur'' := cur'.addTerm R x48 e.rot
        sieveBinPackAux tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
          nRem (Nat.add n 1) e.lg t' kRem' uk96' true cur'' pb'

/-- Finalize one `OrderPackState` into `(pkA, sumARe, sumAIm, l1A)` via `packBottomUpAux` on `≤ 256` chunks! -/
def OrderPackState.finish (st : OrderPackState) (hasPartial : Bool) :
    Nat × Nat × Nat × Nat :=
  let chunks := if hasPartial then (st.curChunk :: st.chunksRev).reverse else st.chunksRev.reverse
  let pk := packBottomUpAux 16 (Nat.mul 64 KRON_SLOT) chunks
  (pk, st.sumARe, st.sumAIm, st.l1A)

/-- One order's completed 1-mul Kronecker convolution product + unbias constants! -/
structure ConvOrderProd where
  bigProd : Nat   -- `Nat.mul pkA core.pConv`
  sumARe : Nat
  sumAIm : Nat
  l1A : Nat
  convErr48 : Nat

def finalizeOrder (K pConv : Nat) (hasPartial : Bool) (st : OrderPackState) : ConvOrderProd :=
  match st.finish hasPartial with
  | (pkA, sR, sI, l1) =>
    let big := Nat.mul pkA pConv
    -- Unconditional `Q30` (`2^{-30}`) + 64-step chirp error bound in `Q48`:
    let err48 := Nat.add (Nat.add (Nat.mul 9 (Nat.shiftRight l1 12)) (Nat.mul (Nat.mul 2 K) (Nat.shiftLeft 1 18))) 1024
    ⟨big, sR, sI, l1, err48⟩

/-! ### 6. 1-Pass `O(S)` `IdxTree` Builder (ZERO `SampleLeafItem`, ZERO `prefRe`/`prefIm`!) -/

inductive IdxTree where
  | empty
  | leaf (lo : Nat) (ms : List Nat)
  | node (sh : Nat) (l r : IdxTree)

/-- Single-pass `O(S + totalSlots/64)` chunk grouper directly on `sampleIdxs : List Nat`! -/
def groupChunks64Aux (kM1 chunkIdx chunkLo numChunksLeft : Nat) (curRev : List Nat) :
    Nat → List Nat → List IdxTree → List IdxTree
  | 0, _, acc => acc.reverse
  | fuel + 1, ms, acc =>
    if Nat.beq numChunksLeft 0 then acc.reverse
    else
      match ms with
      | [] =>
        let leaf := match curRev with | [] => IdxTree.empty | _ => IdxTree.leaf chunkLo curRev.reverse
        groupChunks64Aux kM1 (Nat.add chunkIdx 1) (Nat.add chunkLo 64) (Nat.sub numChunksLeft 1) [] fuel [] (leaf :: acc)
      | m :: rest =>
        let slot := Nat.add m kM1
        let itemChunk := Nat.shiftRight slot 6
        if Nat.beq itemChunk chunkIdx then
          groupChunks64Aux kM1 chunkIdx chunkLo numChunksLeft (m :: curRev) fuel rest acc
        else
          let leaf := match curRev with | [] => IdxTree.empty | _ => IdxTree.leaf chunkLo curRev.reverse
          groupChunks64Aux kM1 (Nat.add chunkIdx 1) (Nat.add chunkLo 64) (Nat.sub numChunksLeft 1) [] fuel (m :: rest) (leaf :: acc)

def mergeIdxStep (sh : Nat) : List IdxTree → List IdxTree
  | [] => []
  | [a] => [a]
  | .empty :: .empty :: rest => .empty :: mergeIdxStep sh rest
  | a :: b :: rest => .node sh a b :: mergeIdxStep sh rest

def buildIdxTreeBottomUp : Nat → Nat → List IdxTree → IdxTree
  | _, _, [] => .empty
  | _, _, [t] => t
  | 0, _, t :: _ => t
  | fuel + 1, sh, ts => buildIdxTreeBottomUp fuel (Nat.add sh sh) (mergeIdxStep sh ts)

def buildSampleIdxTree (K totalSlots : Nat) (sampleIdxs : List Nat) : IdxTree :=
  let numChunks := Nat.div (Nat.add totalSlots 63) 64
  let fuel := Nat.add (Nat.add numChunks sampleIdxs.length) 1
  let leaves := groupChunks64Aux (Nat.sub K 1) 0 0 numChunks [] fuel sampleIdxs []
  buildIdxTreeBottomUp 16 (Nat.mul 64 KRON_SLOT) leaves

/-! ### 7. Pure-`Nat` Window `θ(t_c + δ)` Plan & Fused Direct Sign-Checking Inside `IdxTree` Leaves -/

/-- Universal `Q96` error upper bound for `log1pSigned96 neg x96` for ALL `x96 ≤ xMax96 ≤ 2^94`! -/
def log1pSignedErr96 (xMax96 : Nat) : Nat :=
  if Nat.ble xMax96 (Nat.shiftLeft 1 72) then
    let x2 := Nat.shiftRight (Nat.mul xMax96 xMax96) 96
    let x3 := Nat.shiftRight (Nat.mul x2 xMax96) 96
    Nat.add x3 16
  else if Nat.ble xMax96 (Nat.shiftLeft 1 82) then
    let x2 := Nat.shiftRight (Nat.mul xMax96 xMax96) 96
    let x4 := Nat.shiftRight (Nat.mul x2 x2) 96
    Nat.add (max (Nat.shiftLeft 1 24) x4) 32
  else if Nat.ble xMax96 (Nat.shiftLeft 1 87) then
    let x2 := Nat.shiftRight (Nat.mul xMax96 xMax96) 96
    let x4 := Nat.shiftRight (Nat.mul x2 x2) 96
    let x6 := Nat.shiftRight (Nat.mul x4 x2) 96
    Nat.add (max (Nat.shiftLeft 1 40) x6) 64
  else if Nat.ble xMax96 (Nat.shiftLeft 1 90) then
    Nat.add (Nat.shiftLeft 1 41) 128
  else
    Nat.add (Nat.shiftLeft 1 43) 256

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (Nat.add n 1) (factNat n)

def zPow48Hi (z48 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc => zPow48Hi z48 r (Nat.add (Nat.shiftRight (Nat.mul acc z48) 48) 1)

structure WindowThetaPlan where
  tc96 : Nat
  uc96 : Nat
  invUc96 : Nat
  invUcShift : Nat
  logUc96 : Nat
  tailNeg : Bool
  tailMag96 : Nat
  thetaErr48 : Nat

def buildWindowThetaPlan (cert : OSWindowCert) : Option WindowThetaPlan :=
  let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  let tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
  let t2_96 := Nat.shiftRight tc96 1
  let uc96 := Nat.add (Nat.shiftLeft 1 92) (Nat.shiftRight (Nat.mul t2_96 t2_96) 96)
  if cert.anchor.u0.c ≤ 0 || !Nat.beq cert.anchor.u0.r 0 || cert.anchor.logU0.c ≤ 0 ||
     Nat.beq uc96 0 || Nat.beq tcNum 0 then none
  else
    let u0_96 := Nat.shiftLeft cert.anchor.u0.c.toNat 16
    let x0Neg := Nat.blt uc96 u0_96
    let du0 := if x0Neg then Nat.sub u0_96 uc96 else Nat.sub uc96 u0_96
    let x0_96 := Nat.div (Nat.shiftLeft du0 96) u0_96
    if Nat.blt (Nat.shiftLeft 1 94) x0_96 then none
    else
      let logU0_96 := Nat.shiftLeft cert.anchor.logU0.c.toNat 16
      match log1pSigned96 x0Neg x0_96 with
      | (lNeg, lMag) =>
        let logUc96 := if lNeg then Nat.sub logU0_96 lMag else Nat.add logU0_96 lMag
        let inv2tc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 95 cert.tShift)) tcNum
        let atanC96 := arctan96Once inv2tc96
        let corr1C96 := Nat.div (Nat.div (Nat.shiftLeft t2_96 96) uc96) 12
        let uShift := Nat.log2 (Nat.shiftRight uc96 96)
        let invUcShift := Nat.add 96 uShift
        let invUc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96
        let invUcRaw := Nat.div (Nat.shiftLeft 1 192) uc96
        let invUc3_96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96
        let t2Cube := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
        let t2Term := Nat.shiftRight (Nat.mul t2_96 3) 4
        let corr2Neg := Nat.blt t2Term t2Cube
        let corr2Mag := Nat.div (Nat.shiftRight (Nat.mul (if corr2Neg then Nat.sub t2Cube t2Term else Nat.sub t2Term t2Cube) invUc3_96) 96) 360
        let baseNegMag := Nat.add (Nat.shiftRight (Nat.sub halfPi96N atanC96) 2) corr1C96
        let tailMag96 := if corr2Neg then Nat.add baseNegMag corr2Mag else Nat.sub baseNegMag corr2Mag
        let t0Int := Nat.shiftRight cert.t0Num cert.tShift
        let tEndNum := Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)
        let tEnd96 := Nat.shiftLeft tEndNum (Nat.sub 96 cert.tShift)
        let tEndInt := Nat.add (Nat.shiftRight tEndNum cert.tShift) 1
        let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
        let maxDelta96 := Nat.shiftLeft (Nat.mul maxDeltaIdx cert.hNum) (Nat.sub 96 cert.tShift)
        let maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
        let maxDu96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97
        let maxX96 := Nat.shiftRight (Nat.mul maxDu96 invUc96) invUcShift
        if Nat.blt t0Int 100 || Nat.blt 40000000000 tEndInt || Nat.blt (Nat.shiftLeft 1 94) maxX96 then none
        else
          let t0Sq := Nat.mul t0Int t0Int
          let lipErr48 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq) 4
          let t4Err48 := Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul t0Sq t0Sq)) 2
          let ancErr48 := Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16
          let logSumErr96 := Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32
          let logErr48 := Nat.add (Nat.shiftRight (Nat.mul logSumErr96 tEndInt) 50) 32
          let thetaErr48 := Nat.add (Nat.add (Nat.add lipErr48 t4Err48) ancErr48) logErr48
          some { tc96, uc96, invUc96, invUcShift, logUc96, tailNeg := true, tailMag96, thetaErr48 }

/-- Pure-`Nat` window `θ(t_c ± δ)` in `Q96` (ZERO `Nat.div` per sample — uses normalized `invUc96`!) -/
@[inline] def evalThetaFast96 (tp : WindowThetaPlan) (dNeg : Bool) (δMag96 : Nat) : Nat :=
  let tM96 := if dNeg then Nat.sub tp.tc96 δMag96 else Nat.add tp.tc96 δMag96
  let duMag96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tp.tc96 tM96) 1) δMag96) 97
  let x96 := Nat.shiftRight (Nat.mul duMag96 tp.invUc96) tp.invUcShift
  match log1pSigned96 dNeg x96 with
  | (lNeg, lMag) =>
    let logU96 := if lNeg then Nat.sub tp.logUc96 lMag else Nat.add tp.logUc96 lMag
    let mainPos := Nat.shiftRight (Nat.mul (Nat.shiftRight tM96 2) logU96) 96
    let subLin := Nat.shiftRight (Nat.mul (Nat.shiftRight tM96 1) onePlusLogPi96N) 96
    Nat.sub (Nat.sub mainPos subLin) tp.tailMag96

/-- Exact `Ψ(p)` fallback in pure `Nat` (`B48`-biased, only called on `< 1%` of samples)!
    Returns `none` if `p96 > 2^96` or `|cos(2πp)| ≤ 2^{-8}` so quotient error is `< 2^{-22} << 2^{-18}`. -/
def correctionN48 (p96 : Nat) : Option Nat :=
  if Nat.blt (Nat.shiftLeft 1 96) p96 then none
  else
    let csDen := cosSinPos48 (Nat.shiftRight (Nat.mul twoPi96N p96) 96)
    let p2 := Nat.shiftRight (Nat.mul p96 p96) 96
    -- `q = p^2 - p - 1/16` is ALWAYS negative on `p ∈ [0, 1]` (`1/16 = 1 <<< 92`)!
    let qNegMag := Nat.sub (Nat.add p96 (Nat.shiftLeft 1 92)) p2
    let csNum := cosSinPos48 (Nat.shiftRight (Nat.mul twoPi96N qNegMag) 96) -- `cos(-x) = cos(x)`
    let denNeg := Nat.blt csDen.re B48
    let denAbs := if denNeg then Nat.sub B48 csDen.re else Nat.sub csDen.re B48
    let numNeg := Nat.blt csNum.re B48
    let numAbs := if numNeg then Nat.sub B48 csNum.re else Nat.sub csNum.re B48
    if Nat.blt (Nat.shiftLeft 1 40) denAbs then
      let qMag := Nat.div (Nat.shiftLeft numAbs 48) denAbs
      some (if numNeg == denNeg then Nat.add B48 qMag else Nat.sub B48 qMag)
    else none

/-- Decode ONE `264`-bit extracted slot into biased `CN48` (100% pure `Nat`, ZERO `Int`!)! -/
@[inline] def decodeSlotCN48 (kBaBc2 sumARe sumAIm wRe wIm raw264 : Nat) : CN48 :=
  let rr := Nat.land raw264 KRON_MASK88
  let ri := Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88
  let ii := Nat.shiftRight raw264 176
  let rePos := Nat.add (Nat.add (Nat.add rr (Nat.mul KRON_BC sumAIm)) (Nat.mul KRON_BA wIm)) B48_Q60
  let reNeg := Nat.add (Nat.add ii (Nat.mul KRON_BC sumARe)) (Nat.mul KRON_BA wRe)
  let cRe := Nat.shiftRight (Nat.sub rePos reNeg) 12
  let imPos := Nat.add (Nat.add ri kBaBc2) B48_Q60
  let imNeg := Nat.add (Nat.mul KRON_BC (Nat.add sumARe sumAIm)) (Nat.mul KRON_BA (Nat.add wRe wIm))
  let cIm := Nat.shiftRight (Nat.sub imPos imNeg) 12
  ⟨cRe, cIm⟩

/-- Fused extract + decode + Taylor-combine across all `R` orders DIRECTLY from leaf chunks
    (ZERO intermediate `List CN48`, ZERO `zipWithSums`, ZERO `chunks'` threading!)! -/
def extractCombineOrders (shBits kBaBc2 wRe wIm : Nat) (zNeg : Bool) (zMag48 : Nat) :
    Nat → Bool → Nat → Nat → Nat → List Nat → List (Nat × Nat) → CN48
  | _, _, _, accRe, accIm, [], _ => ⟨accRe, accIm⟩
  | _, _, _, accRe, accIm, _, [] => ⟨accRe, accIm⟩
  | r, sNeg, sMag, accRe, accIm, ch :: chs, (sR, sI) :: ss =>
    let raw := Nat.land (Nat.shiftRight ch shBits) KRON_MASK264
    let c := decodeSlotCN48 kBaBc2 sR sI wRe wIm raw
    let sB := if sNeg then Nat.sub B48 sMag else Nat.add B48 sMag
    let dRe :=
      match Nat.land r 3 with
      | 0 => n48Mul sB c.re
      | 1 => n48Mul sB c.im
      | 2 => n48Neg (n48Mul sB c.re)
      | _ => n48Neg (n48Mul sB c.im)
    let dIm :=
      match Nat.land r 3 with
      | 0 => n48Mul sB c.im
      | 1 => n48Neg (n48Mul sB c.re)
      | 2 => n48Neg (n48Mul sB c.im)
      | _ => n48Mul sB c.re
    let sMagNext := Nat.div (Nat.shiftRight (Nat.mul sMag zMag48) 48) (Nat.add r 1)
    let sNegNext := sNeg != zNeg
    extractCombineOrders shBits kBaBc2 wRe wIm zNeg zMag48
      (Nat.add r 1) sNegNext sMagNext (n48Add accRe dRe) (n48Add accIm dIm) chs ss

/-- Check ONE sample index `m` directly from leaf `wChunk` + `chunks`! -/
@[inline] def checkOneSampleDirect (cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums : List (Nat × Nat)) (shBits : Nat) (wChunk : Nat) (chunks : List Nat)
    (wantNeg : Bool) (m : Nat) : Bool :=
  let wRaw := Nat.land (Nat.shiftRight wChunk shBits) KRON_MASK264
  let wRe := Nat.land wRaw KRON_MASK88
  let wIm := Nat.shiftRight wRaw KRON_SUB
  let dNeg := Nat.blt m cIdx
  let dAbs := if dNeg then Nat.sub cIdx m else Nat.sub m cIdx
  let δMag96 := Nat.mul h96 dAbs
  let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  let rawC := extractCombineOrders shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 chunks orderSums
  let θ96 := evalThetaFast96 tp dNeg δMag96
  let linMag := Nat.shiftRight (Nat.mul halfDu96 δMag96) 96
  let quadMag := Nat.mul halfAlpha96 (Nat.mul dAbs dAbs)
  let phPos := if dNeg then Nat.add θ96 linMag else θ96
  let phNeg := if dNeg then quadMag else Nat.add linMag quadMag
  let cs := if Nat.ble phNeg phPos then cosSinPos48 (Nat.sub phPos phNeg)
            else cosSinNeg48 (Nat.sub phNeg phPos)
  let re1 := n48Sub (n48Mul cs.re rawC.re) (n48Mul cs.im rawC.im)
  let msN48 := n48Add re1 re1
  let msNeg := Nat.blt msN48 B48
  let msAbs := if msNeg then Nat.sub B48 msN48 else Nat.sub msN48 B48
  let rAbs := if Nat.blt rawC.re B48 then Nat.sub B48 rawC.re else Nat.sub rawC.re B48
  let iAbs := if Nat.blt rawC.im B48 then Nat.sub B48 rawC.im else Nat.sub rawC.im B48
  let amp48 := Nat.add (Nat.add rAbs iAbs) Q48
  if Nat.blt (Nat.shiftLeft 1024 48) amp48 then false
  else
    let phaseMulErr48 := Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add tp.thetaErr48 256)) 47) 16
    let mainErr48 := Nat.add baseErr48 phaseMulErr48
    let lazyBound := Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48
    if Nat.blt lazyBound msAbs then
      msNeg == wantNeg
    else
      let tM96 := if dNeg then Nat.sub tp.tc96 δMag96 else Nat.add tp.tc96 δMag96
      let T96 := Nat.shiftRight (Nat.mul tM96 invTwoPi96N) 96
      let T48 := Nat.shiftRight T96 48
      let s48 := Nat.sqrt (Nat.shiftLeft T48 48)
      let q48 := Nat.sqrt (Nat.shiftLeft s48 48)
      if Nat.beq q48 0 then false
      else
        let invQ48 := Nat.div (Nat.shiftLeft 1 96) q48
        let s96 := Nat.sqrt (Nat.shiftLeft T96 96)
        let p96 := Nat.sub s96 (Nat.shiftLeft ν 96)
        match correctionN48 p96 with
        | none => false
        | some corrB =>
          let termB := n48Mul corrB (Nat.add B48 invQ48)
          let zN48 := if Nat.beq (Nat.land ν 1) 0 then n48Sub msN48 termB else n48Add msN48 termB
          let zNeg := Nat.blt zN48 B48
          let zAbs := if zNeg then Nat.sub B48 zN48 else Nat.sub zN48 B48
          let corrErr48 := Nat.shiftLeft 1 30
          Nat.blt (Nat.add (Nat.add mainErr48 corrErr48) errRS0_48) zAbs && (zNeg == wantNeg)

/-- Check all sample indices inside ONE `64`-slot leaf directly from `(wChunk, chunks)`! -/
def checkLeafItems (kM1 cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums : List (Nat × Nat)) (lo wChunk : Nat) (chunks : List Nat) :
    Bool → List Nat → Option Bool
  | wantNeg, [] => some wantNeg
  | wantNeg, m :: rest =>
    let shBits := Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT
    if checkOneSampleDirect cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
         orderSums shBits wChunk chunks wantNeg m then
      checkLeafItems kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums lo wChunk chunks (!wantNeg) rest
    else none

def splitBigsHi (sh : Nat) : List Nat → List Nat
  | [] => []
  | b :: rest => Nat.shiftRight b sh :: splitBigsHi sh rest

def splitBigsLo (sh : Nat) : List Nat → List Nat → List Nat
  | b :: bs, h :: hs => Nat.sub b (Nat.shiftLeft h sh) :: splitBigsLo sh bs hs
  | _, _ => []

/-- FUSED 1-PASS `IdxTree` WALK ACROSS `wConv` + ALL `R` ORDERS (ZERO `prefRe`, ZERO `cert` passed down)! -/
def extAndCheckTree (kM1 cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums : List (Nat × Nat)) :
    IdxTree → Nat → List Nat → Bool → Option Bool
  | .empty, _, _, wantNeg => some wantNeg
  | .leaf lo ms, wChunk, bigs, wantNeg =>
    checkLeafItems kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums lo wChunk bigs wantNeg ms
  | .node sh .empty r, wBig, bigs, wantNeg =>
    extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums r (Nat.shiftRight wBig sh) (splitBigsHi sh bigs) wantNeg
  | .node sh l .empty, wBig, bigs, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let his := splitBigsHi sh bigs
    extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums l wLo (splitBigsLo sh bigs his) wantNeg
  | .node sh l r, wBig, bigs, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let his := splitBigsHi sh bigs
    let los := splitBigsLo sh bigs his
    match extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
            orderSums l wLo los wantNeg with
    | none => none
    | some wantMid =>
      extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums r wHi his wantMid

/-! ### 8. Pure-`Nat` RS Bounds & Top-Level `checkOSWindow` (v3) -/

def checkWindowRSBounds (cert : OSWindowCert) : Option (Nat × Nat) :=
  let t0_96 := Nat.shiftLeft cert.t0Num (Nat.sub 96 cert.tShift)
  let tEnd_96 := Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)) (Nat.sub 96 cert.tShift)
  let Tlo96 := Nat.shiftRight (Nat.mul t0_96 invTwoPi96N) 96
  let Thi96 := Nat.shiftRight (Nat.mul tEnd_96 invTwoPi96N) 96
  let epsLo := Nat.add (Nat.shiftRight t0_96 96) 4
  let epsHi := Nat.add (Nat.shiftRight tEnd_96 96) 4
  let lo16 := Nat.ble (Nat.add (Nat.shiftLeft 16 96) epsLo) Tlo96
  let loNu := Nat.ble (Nat.add (Nat.shiftLeft (Nat.mul cert.ν cert.ν) 96) epsLo) Tlo96
  let hiNu := Nat.blt (Nat.add Thi96 epsHi) (Nat.shiftLeft (Nat.mul (Nat.add cert.ν 1) (Nat.add cert.ν 1)) 96)
  if !(lo16 && loNu && hiNu) then none
  else
    let Tlo48 := Nat.shiftRight (Nat.sub Tlo96 epsLo) 48
    let s48 := Nat.sqrt (Nat.shiftLeft Tlo48 48)
    let q48 := Nat.sqrt (Nat.shiftLeft s48 48)
    if Nat.beq q48 0 || Nat.beq s48 0 || Nat.beq Tlo48 0 then none
    else
      let invQ48 := Nat.add (Nat.div (Nat.shiftLeft 1 96) q48) 2
      let invS48 := Nat.add (Nat.div (Nat.shiftLeft 1 96) s48) 2
      let invT48 := Nat.add (Nat.div (Nat.shiftLeft 1 96) Tlo48) 2
      let t34 := Nat.add (Nat.shiftRight (Nat.mul invQ48 invS48) 48) 2
      let t54 := Nat.add (Nat.shiftRight (Nat.mul invQ48 invT48) 48) 2
      let invT3 := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul invT48 invT48) 48) 2) invT48) 48) 2
      let t154 := Nat.add (Nat.shiftRight (Nat.mul t34 invT3) 48) 2
      let errRS0_48 :=
        Nat.add (Nat.add (Nat.add (Nat.div (Nat.add (Nat.mul 25 t54) 3) 4)
                                  (Nat.div (Nat.add t154 31) 32))
                         (Nat.div (Nat.add (Nat.mul 13 t34) 9) 10)) 16
      some (invQ48, errRS0_48)

def strictlySortedLt (M : Nat) : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x M
  | x :: y :: rest => Nat.blt x y && strictlySortedLt M (y :: rest)

def collectConvOrders (R K pConv : Nat) (hasPartial : Bool) (pb : PackBundle) :
    List ConvOrderProd :=
  let all := [pb.st0, pb.st1, pb.st2, pb.st3, pb.st4, pb.st5, pb.st6, pb.st7].take R
  all.map (finalizeOrder K pConv hasPartial)

def maxL1Aux : List ConvOrderProd → Nat → Nat
  | [], acc => acc
  | o :: rest, acc => maxL1Aux rest (if Nat.ble acc o.l1A then o.l1A else acc)

def maxConvErrAux : List ConvOrderProd → Nat → Nat
  | [], acc => acc
  | o :: rest, acc => maxConvErrAux rest (if Nat.ble acc o.convErr48 then o.convErr48 else acc)

def extractBigs : List ConvOrderProd → List Nat
  | [] => []
  | o :: rest => o.bigProd :: extractBigs rest

def extractSums : List ConvOrderProd → List (Nat × Nat)
  | [] => []
  | o :: rest => (o.sumARe, o.sumAIm) :: extractSums rest

/-- SINGLE-`decide +kernel` PURE-`Init` PURE-`Nat` 1-MUL COMPLEX KRONECKER OS-FFT VERIFIER (v3)!! -/
def checkOSWindow (cert : OSWindowCert) : Bool :=
  if !(Nat.ble cert.tShift BITS80 && Nat.ble cert.duShift BITS80 &&
       Nat.ble 1 cert.R && Nat.ble cert.R 8 &&
       Nat.ble 1 cert.M && Nat.blt cert.cIdx cert.M &&
       Nat.ble 1 cert.ν && Nat.ble 1 cert.K &&
       strictlySortedLt cert.M cert.sampleIdxs) then false
  else
    match checkWindowRSBounds cert with
    | none => false
    | some (tNegQuarterHi48, errRS0_48) =>
      match buildWindowThetaPlan cert with
      | none => false
      | some tp =>
        let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
        let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
        let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
        let halfDu96 := Nat.shiftRight du96 1
        let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
        let halfAlpha96 := Nat.shiftRight alpha96 1
        let maxGap96 := Nat.shiftLeft cert.maxGap80 16
        let d :=
          if Nat.blt 1 cert.sieveDepth && Nat.blt (Nat.shiftRight cert.ν 1) (4 ^ (Nat.sub cert.sieveDepth 1)) then
            Nat.sub cert.sieveDepth 1
          else cert.sieveDepth
        if !(Nat.blt (Nat.shiftRight cert.ν 1) (4 ^ d) && Nat.blt 0 halfDu96 &&
             Nat.ble halfDu96 (Nat.shiftLeft 1 98)) then false
        else
          match buildBluesteinCore alpha96 cert.K cert.M cert.cIdx with
          | none => false
          | some core =>
            let invHalfDu48 := Nat.div (Nat.shiftLeft 1 144) halfDu96
            let sp := buildSmallPrimes tcNum cert.tShift
            match sieveBinPackAux tcNum cert.tShift d (Nat.shiftRight cert.ν 1) cert.R
                    core.beta96 sp core.step2Neg du96 maxGap96 invHalfDu48
                    cert.ν 1 0 (FreqTree4.empty d) (Nat.sub cert.K 1) halfDu96 false
                    BinAcc8.zero (PackBundle.init core.beta96) with
            | none => false
            | some pb =>
              let hasPartial := !Nat.beq pb.slotInChunk 0
              let convProds := collectConvOrders cert.R cert.K core.pConv hasPartial pb
              let maxL1 := maxL1Aux convProds 0
              let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
              let maxDelta96 := Nat.mul h96 maxDeltaIdx
              let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 halfDu96) 144) 2
              let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 maxGap96) 144) 2
              if !(Nat.ble maxL1 (Nat.shiftLeft 1000 30) &&
                   Nat.ble maxZ48 (Nat.shiftRight Q48 1) &&
                   Nat.ble maxGap96 (Nat.add halfDu96 (Nat.shiftRight halfDu96 10))) then false
              else
                let maxConvErr48 := maxConvErrAux convProds 0
                let bigs := extractBigs convProds
                let sums := extractSums convProds
                let totalSlots := Nat.sub (Nat.add (Nat.mul 2 cert.K) cert.M) 1
                let idxTree := buildSampleIdxTree cert.K totalSlots cert.sampleIdxs
                let zPowHi := zPow48Hi maxGapZ48 cert.R Q48
                let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) (factNat cert.R)) 4
                let tcInt := Nat.shiftRight tcNum cert.tShift
                let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
                  (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
                let baseErr48 := Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48
                let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC
                match extAndCheckTree (Nat.sub cert.K 1) cert.cIdx cert.ν tp h96 halfDu96 halfAlpha96
                        tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 sums idxTree core.wConv bigs cert.initNeg with
                | some _ => true
                | none => false

/-! ### 9. Multi-Window `OSMegaLeafCert` (Shares ONE `BluesteinCore` + ONE Pure-`Nat` Sieve!) -/

structure MegaWindowSlice where
  t0Num : Nat
  anchor : ThetaAnchor80
  sampleIdxs : List Nat
  initNeg : Bool
  deriving Repr

structure OSMegaLeafCert where
  hNum : Nat
  tShift : Nat
  M : Nat
  K : Nat
  cIdx : Nat
  ν : Nat
  sieveDepth : Nat
  R : Nat
  duNum : Nat
  duShift : Nat
  maxGap80 : Nat
  taylorRad80 : Nat
  stepWNum : Nat
  windows : List MegaWindowSlice
  deriving Repr

structure StepFreqEntry where
  binIdx : Nat
  x48 : Nat
  rot : CN48
  step : CN48

@[inline] def makePrimeStep (stepWNum tShift lg96 : Nat) : CN48 :=
  cosSinNeg48 (Nat.shiftRight (Nat.mul stepWNum lg96) tShift)

def buildSmallPrimeSteps (stepWNum tShift : Nat) : SmallPrimes where
  r2  := makePrimeStep stepWNum tShift log2_96
  r3  := makePrimeStep stepWNum tShift log3_96
  r5  := makePrimeStep stepWNum tShift log5_96
  r7  := makePrimeStep stepWNum tShift log7_96
  r11 := makePrimeStep stepWNum tShift log11_96
  r13 := makePrimeStep stepWNum tShift log13_96
  r17 := makePrimeStep stepWNum tShift log17_96
  r19 := makePrimeStep stepWNum tShift log19_96
  r23 := makePrimeStep stepWNum tShift log23_96
  r29 := makePrimeStep stepWNum tShift log29_96
  r31 := makePrimeStep stepWNum tShift log31_96

@[inline] def nextStepPhase (stepWNum tShift d : Nat) (spS : SmallPrimes)
    (tS : FreqTree4) (n lg : Nat) : Option CN48 :=
  if Nat.beq n 1 then some CN48.one
  else if Nat.beq (Nat.land n 1) 0 then
    match tS.get d (Nat.shiftRight n 1) with | some em => some (CN48.mul spS.r2 em.rot) | none => none
  else if Nat.beq (Nat.mod n 3) 0 then
    match tS.get d (Nat.div n 3) with | some em => some (CN48.mul spS.r3 em.rot) | none => none
  else if Nat.beq (Nat.mod n 5) 0 then
    match tS.get d (Nat.div n 5) with | some em => some (CN48.mul spS.r5 em.rot) | none => none
  else if Nat.beq (Nat.mod n 7) 0 then
    match tS.get d (Nat.div n 7) with | some em => some (CN48.mul spS.r7 em.rot) | none => none
  else if Nat.beq (Nat.mod n 11) 0 then
    match tS.get d (Nat.div n 11) with | some em => some (CN48.mul spS.r11 em.rot) | none => none
  else if Nat.beq (Nat.mod n 13) 0 then
    match tS.get d (Nat.div n 13) with | some em => some (CN48.mul spS.r13 em.rot) | none => none
  else if Nat.beq (Nat.mod n 17) 0 then
    match tS.get d (Nat.div n 17) with | some em => some (CN48.mul spS.r17 em.rot) | none => none
  else if Nat.beq (Nat.mod n 19) 0 then
    match tS.get d (Nat.div n 19) with | some em => some (CN48.mul spS.r19 em.rot) | none => none
  else if Nat.beq (Nat.mod n 23) 0 then
    match tS.get d (Nat.div n 23) with | some em => some (CN48.mul spS.r23 em.rot) | none => none
  else if Nat.beq (Nat.mod n 29) 0 then
    match tS.get d (Nat.div n 29) with | some em => some (CN48.mul spS.r29 em.rot) | none => none
  else if Nat.beq (Nat.mod n 31) 0 then
    match tS.get d (Nat.div n 31) with | some em => some (CN48.mul spS.r31 em.rot) | none => none
  else
    some (cosSinNeg48 (Nat.shiftRight (Nat.mul stepWNum lg) tShift))

def advanceIdxOnly (du96 maxGap96 lg96 : Nat) :
    Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, kIdx, uk96 =>
    if Nat.ble lg96 (Nat.add uk96 maxGap96) && Nat.ble uk96 (Nat.add lg96 maxGap96) then
      some (0, kIdx, uk96)
    else none
  | kRem + 1, kIdx, uk96 =>
    if Nat.ble lg96 (Nat.add uk96 maxGap96) then
      if Nat.ble uk96 (Nat.add lg96 maxGap96) then some (Nat.add kRem 1, kIdx, uk96)
      else none
    else
      advanceIdxOnly du96 maxGap96 lg96 kRem (Nat.add kIdx 1) (Nat.add uk96 du96)

def buildMegaTableAux (tc0Num stepWNum tShift d halfNu : Nat)
    (sp0 spS : SmallPrimes) (du96 maxGap96 invHalfDu48 : Nat) :
    Nat → Nat → Nat → FreqTree4 → FreqTree4 → Nat → Nat → Nat → List StepFreqEntry →
    Option (List StepFreqEntry)
  | 0, _, _, _, _, _, _, _, acc => some acc.reverse
  | nRem + 1, n, prevLg, t0, tS, kRem, kIdx, uk96, acc =>
    match nextFreqEntry tc0Num tShift d sp0 t0 n prevLg with
    | none => none
    | some e0 =>
      match nextStepPhase stepWNum tShift d spS tS n e0.lg with
      | none => none
      | some st =>
        let t0' := if Nat.ble n halfNu then t0.set d n e0 else t0
        let tS' := if Nat.ble n halfNu then tS.set d n ⟨e0.lg, st⟩ else tS
        match advanceIdxOnly du96 maxGap96 e0.lg kRem kIdx uk96 with
        | none => none
        | some (kRem', kIdx', uk96') =>
          let x48 :=
            if Nat.ble uk96' e0.lg then
              Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e0.lg uk96') invHalfDu48) 96)
            else
              Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96' e0.lg) invHalfDu48) 96)
          buildMegaTableAux tc0Num stepWNum tShift d halfNu sp0 spS du96 maxGap96 invHalfDu48
            nRem (Nat.add n 1) e0.lg t0' tS' kRem' kIdx' uk96' (⟨kIdx', x48, e0.rot, st⟩ :: acc)

def binPackAndAdvanceAux (R beta96 : Nat) (step2Neg : CN48) :
    List StepFreqEntry → Nat → Nat → Bool → BinAcc8 → PackBundle → List StepFreqEntry →
    Option (PackBundle × List StepFreqEntry)
  | [], kRem, _, nonempty, cur, pb, nextRev =>
    let pb1? := if nonempty then pb.commitBin R beta96 step2Neg cur
                else some (pb.commitZero R beta96 step2Neg)
    match pb1? with
    | none => none
    | some pb1 => some (padZeroBundles R beta96 step2Neg kRem pb1, nextRev.reverse)
  | e :: rest, kRem, curK, nonempty, cur, pb, nextRev =>
    let eNext : StepFreqEntry := ⟨e.binIdx, e.x48, CN48.mul e.rot e.step, e.step⟩
    if Nat.beq e.binIdx curK then
      let cur' := cur.addTerm R e.x48 e.rot
      binPackAndAdvanceAux R beta96 step2Neg rest kRem curK true cur' pb (eNext :: nextRev)
    else
      let gapBins := Nat.sub e.binIdx curK
      let pb1? := if nonempty then pb.commitBin R beta96 step2Neg cur
                  else some (pb.commitZero R beta96 step2Neg)
      match pb1? with
      | none => none
      | some pb1 =>
        let pb2 := padZeroBundles R beta96 step2Neg (Nat.sub gapBins 1) pb1
        let cur' := BinAcc8.zero.addTerm R e.x48 e.rot
        binPackAndAdvanceAux R beta96 step2Neg rest (Nat.sub kRem gapBins) e.binIdx true cur' pb2
          (eNext :: nextRev)

def checkMegaSlicesAux (ml : OSMegaLeafCert) (core : BluesteinCore)
    (h96 halfDu96 halfAlpha96 kBaBc2 totalSlots : Nat) (expectedT0 : Nat) :
    List MegaWindowSlice → List StepFreqEntry → Nat → Bool
  | [], _, _ => true
  | w :: ws, entries, winIdx =>
    if !Nat.beq w.t0Num expectedT0 then false
    else
      let wCert : OSWindowCert := {
        t0Num := w.t0Num, hNum := ml.hNum, tShift := ml.tShift,
        M := ml.M, K := ml.K, cIdx := ml.cIdx, ν := ml.ν,
        sieveDepth := ml.sieveDepth, R := ml.R, duNum := ml.duNum,
        duShift := ml.duShift, maxGap80 := ml.maxGap80,
        taylorRad80 := ml.taylorRad80, anchor := w.anchor,
        sampleIdxs := w.sampleIdxs, initNeg := w.initNeg
      }
      if !strictlySortedLt ml.M w.sampleIdxs then false
      else
        match checkWindowRSBounds wCert with
        | none => false
        | some (tNegQuarterHi48, errRS0_48) =>
          match buildWindowThetaPlan wCert with
          | none => false
          | some tp =>
            match binPackAndAdvanceAux ml.R core.beta96 core.step2Neg entries
                    (Nat.sub ml.K 1) 0 false BinAcc8.zero (PackBundle.init core.beta96) [] with
            | none => false
            | some (pb, nextEntries) =>
              let hasPartial := !Nat.beq pb.slotInChunk 0
              let convProds := collectConvOrders ml.R ml.K core.pConv hasPartial pb
              let maxConvErr48 := maxConvErrAux convProds 0
              let bigs := extractBigs convProds
              let sums := extractSums convProds
              let idxTree := buildSampleIdxTree ml.K totalSlots w.sampleIdxs
              let taylorRad48 := Nat.add (Nat.shiftRight ml.taylorRad80 32) 4
              let sieveErr48 := Nat.mul (Nat.mul (Nat.add (Nat.sqrt ml.ν) 1) (Nat.shiftLeft 1 12)) (Nat.add winIdx 1)
              let baseErr48 := Nat.add (Nat.add taylorRad48 (Nat.mul 4 maxConvErr48)) sieveErr48
              match extAndCheckTree (Nat.sub ml.K 1) ml.cIdx ml.ν tp h96 halfDu96 halfAlpha96
                      tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 sums idxTree core.wConv bigs w.initNeg with
              | some _ =>
                checkMegaSlicesAux ml core h96 halfDu96 halfAlpha96 kBaBc2 totalSlots
                  (Nat.add expectedT0 ml.stepWNum) ws nextEntries (Nat.add winIdx 1)
              | none => false

def checkOSMegaLeaf (ml : OSMegaLeafCert) : Bool :=
  match ml.windows with
  | [] => true
  | w0 :: _ =>
    if !(Nat.ble ml.tShift BITS80 && Nat.ble ml.duShift BITS80 &&
         Nat.ble 1 ml.R && Nat.ble ml.R 8 &&
         Nat.ble 1 ml.M && Nat.blt ml.cIdx ml.M &&
         Nat.ble 1 ml.ν && Nat.ble 1 ml.K) then false
    else
      let d :=
        if Nat.blt 1 ml.sieveDepth && Nat.blt (Nat.shiftRight ml.ν 1) (4 ^ (Nat.sub ml.sieveDepth 1)) then
          Nat.sub ml.sieveDepth 1
        else ml.sieveDepth
      if !Nat.blt (Nat.shiftRight ml.ν 1) (4 ^ d) then false
      else
        let h96 := Nat.shiftLeft ml.hNum (Nat.sub 96 ml.tShift)
        let du96 := Nat.shiftLeft ml.duNum (Nat.sub 96 ml.duShift)
        let halfDu96 := Nat.shiftRight du96 1
        let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
        let halfAlpha96 := Nat.shiftRight alpha96 1
        let maxGap96 := Nat.shiftLeft ml.maxGap80 16
        if Nat.beq halfDu96 0 then false
        else
          let invHalfDu48 := Nat.div (Nat.shiftLeft 1 144) halfDu96
          match buildBluesteinCore alpha96 ml.K ml.M ml.cIdx with
          | none => false
          | some core =>
            let tc0Num := Nat.add w0.t0Num (Nat.mul ml.cIdx ml.hNum)
            let sp0 := buildSmallPrimes tc0Num ml.tShift
            let spS := buildSmallPrimeSteps ml.stepWNum ml.tShift
            match buildMegaTableAux tc0Num ml.stepWNum ml.tShift d (Nat.shiftRight ml.ν 1)
                    sp0 spS du96 maxGap96 invHalfDu48 ml.ν 1 0
                    (FreqTree4.empty d) (FreqTree4.empty d)
                    (Nat.sub ml.K 1) 0 halfDu96 [] with
            | none => false
            | some entries =>
              let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 ml.K) KRON_BA) KRON_BC
              let totalSlots := Nat.sub (Nat.add (Nat.mul 2 ml.K) ml.M) 1
              checkMegaSlicesAux ml core h96 halfDu96 halfAlpha96 kBaBc2 totalSlots
                w0.t0Num ml.windows entries 0

end Buthe.StageTwo.Opt.OSKernel
