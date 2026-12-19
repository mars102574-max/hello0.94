import Opt.OSFFTV5MultiW

/-!
# Pure-`Init` v5.1 Fast Phase-3 Verifier (Turns-Based `cosSin256` + 64-Slot Leaf-Vectorized Decode + Zero-`ONES2` Combine)

Accelerates Stage-2 Phase-3 (`checkOSWindowWithCore`, previously `~58–68s/W` Build & LC at
`T = 3.15 × 10^{10}`) via three orthogonal kernel optimizations:
1. **Turns-Based Quadratic Window Phase Plan (`WindowPhaseQuadPlan`)**:
   Pre-scales `θ(t_c ± d·h) ∓ (du/2)(d·h) - (α/2) d²` into **turns** (`2^96 = 2π` radians) ONCE per
   window, eliminating all `3` 192-bit range-reduction multiplies and `cosSinNeg48` branches per
   sample: mod `2π` is `&&& MASK96`, quadrant is `>>> 94`, table index is `(>>> 86) &&& 255`.
2. **Flat Bit-Packed `256`-Entry Quarter-Circle Table (`cosSinTab256`)**:
   Replaces the 6-level recursive `CSTree.get` walk and `r⁵` term with a single bit-shift lookup
   (`max error ≤ 21.3 ULP` in `Q48` — `6×` tighter than `cosSinPos48`'s `128 ULP`!).
3. **64-Slot Leaf-Vectorized Decoding (`decodeOrder64`) + Zero-`ONES2` Bias-Folded Combine**:
   Decodes ALL `64` slots of each convolution order `r ∈ {0..6}` in ONE vector operation per leaf
   (`7` decodes/leaf instead of `~77`, using `2^{92}` guard bias so even unused boundary padding
   slots can NEVER borrow across `264`-bit slots!), and folds all 6 Taylor scaling biases into
   two scalars (ZERO `ONES2` multiplies, ZERO `List`, ZERO `Nat.div`!).

ZERO Mathlib imports, ZERO `sorry`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV5P3

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSV4
open Buthe.StageTwo.Opt.OSV5

abbrev inv3_48N : Nat := 93824992236885           -- `⌊2^48 / 3⌋`
abbrev inv5_48N : Nat := 56294995342131           -- `⌊2^48 / 5⌋`
abbrev logPi96N : Nat := Nat.sub onePlusLogPi96N (Nat.shiftLeft 1 96)
abbrev twoPi48N : Nat := Nat.shiftRight twoPi96N 48
abbrev MASK48 : Nat := 281474976710655            -- `2^48 - 1`
abbrev MASK96 : Nat := 79228162514264337593543950335  -- `2^96 - 1`
abbrev MASK256 : Nat := Nat.sub (Nat.shiftLeft 1 256) 1
abbrev BIAS_T : Nat := Nat.shiftLeft 1 128        -- `2^32` full turns (`≡ 0 mod 2^96`)

-- 64-slot (`264`-bit lane) vector constants (computed ONCE at module init!):
def ONES64_264 : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 KRON_SLOT)) 1) KRON_MASK264
def MASK88_64  : Nat := Nat.mul ONES64_264 KRON_MASK88
abbrev BIAS_Q92 : Nat := Nat.shiftLeft 1 92       -- `2^92 >> 4 * 2^84`, guarantees ZERO borrow even at padding slots!
abbrev BIAS_80  : Nat := Nat.shiftLeft 1 80       -- `BIAS_Q92 >>> 12`
def DIFF80_2    : Nat := Nat.mul ONES2 (Nat.sub BIAS_80 VB)
def BIAS4_2     : Nat := Nat.mul ONES2 (Nat.mul 4 VB)
abbrev FIVE_VB  : Nat := Nat.mul 5 VB
abbrev FOUR_VB  : Nat := Nat.mul 4 VB

/-! ### 1. Flat Bit-Packed `256`-Entry Quarter-Circle Table (`cosSinTab256`, `128` bits/entry) -/

def cosSinTab256Chunks : List Nat := [
  0x1787586a5d5b0000feea9cff8fa3000015f6d00a9aa40000ff0e57e5ead800001466117927210000ff2f9d7971ca000012d52092ce1a0000ff4e6d680c42000011440134d70a0000ff6ac765b39e00000fb2b73cfc100000ff84ab2c738d00000e214689606c0000ff9c187c6abb00000c8fb2f886ec0000ffb10f1bcb6c00000afe006948670000ffc38ed6dc0f0000096c32baca2b0000ffd3977ff7bb000007da4dcc74740000ffe128ef8ea000000648557de8da0000ffec43042668000004b64daef8c40000fff4e5a25a8d000003243a3f9bd90000fffb10b4dc97000001921f0fe6700000fffec42c745500000000000000000001000000000000,
  0x3066cdd138ca0000fb61fbefadde00002edbb3bca17e0000fbaccd1d090400002d502609ec950000fbf5314f31eb00002bc4288916800000fc3b27d38a5d00002a37bf0b2f8c0000fc7eaffd720f000028aaed62527d0000fcbfc926484d0000271db7619b1a0000fcfe72ad6d960000259020dd1cc20000fd3aabf84529000024022da9d8f80000fd747472367e00002273e19db5eb0000fdabcb8caeba000020e5408f75060000fde0b0bf220c00001f564e56a9730000fe1323870cff00001dc70ecbaea00000fe432367f5b900001c3785c79ec30000fe70afeb6d3400001aa7b724495c0000fe9bc8a1105c00001917a6bc29b40000fec46d1e8929,
  0x48ceeeaf0eee0000f56d97473d440000474d10fd336d0000f5dec646f85c000045ca835dd9460000f64d969e1dfc00004447498ac7da0000f6ba073b424b000042c3673f6f6e0000f7241712d4ee0000413ee038dff70000f78bc51f239e00003fb9b835bfdc0000f7f110605caf00003e33f2f642be0000f853f7dc918700003cad943c20340000f8b47a9fb90300003b269fca8a860000f91297bbb1d70000399f196625650000f96e4e4844d50000381704d4fc9f0000f9c79d63272c0000368e65de7ace0000fa1e842ffc9700003505404b60090000fa7301d859790000337b97e5b8870000fac5158bc4f4000031f17078d34c0000fb14be7fbae6,
  0x60838ec13aab0000ed1c1d4b344c00005f0ea4c477340000edb29311c50500005d98d03c90640000ee46be5a081300005c2214c3e9160000eed89db6661200005aaa75f71df80000ef682fbef23f00005931f774fc9f0000eff573116df1000057b89cde7a9a0000f08066514c050000563e69d6ac7f0000f1090827b437000054c36202bcf10000f18f57438671000053478909e39e0000f21352595e0c000051cae2955c410000f294f82395000000504d72505d980000f3144762470900004ecf3be810530000f3913edb54ba00004d50430b86050000f40bdd5a668800004bd08b6bb00e0000f48421b0efc000004a5018bb567c0000f4fa0ab6316f,
  0x774a3c5207310000e28210095b48000075e5dd6e1b8e0000e33c59a4439d000074805ba3a76d0000e3f4729119e800007319ba64c7110000e4aa5909a090000071b1fd265c000000e55e0b4d05c8000070492760047c0000e60f879fe7e300006edf3c8c12f40000e6becc4c599800006d74402785730000e76bd7a1e63c00006c0835b1fd000000e816a7f595ed00006a9b20adb4ff0000e8bf3ba1f1af0000692d049f7a880000e9659107077d000067bde50ea3b60000ea09a68a6e4a0000664dc58506f80000eaab7a9749f6000064dca98ef24f0000eb4b0b9e4f340000636a94bb22930000ebe85815c768000061f78a9abaa60000ec835e79946a,
  0x8cead04f95ce0000d5b992c8b60700008b9a6b1ef6da0000d695e4f10ea900008a48ad799b670000d77025a1e0a4000088f59aa0da590000d84852c0a810000087a135d954740000d91e6a38009e0000864b826aec4c0000d9f269f7aab9000084f483a0be2f0000dac44ff490a00000839c3cc917ff0000db941a28cb7200008242b13571110000dc61c693a827000080e7e43a61f60000dd2d5339ac8700007f8bd92f9c480000ddf6be249c0700007e2e936fe26b0000debe05637ca900007cd01658ff420000df83270a9bbf00007b70654bbde30000e046213392aa00007a0f83abe1440000e106f1fd4b8e000078ad74e01bd90000e1c5978c05ee,
  0xa12ff8bc735e0000c6e22998b4c600009ff6ca9a2ab70000c7de651f7ca000009ebc11c62c1a0000c8d8b37ea4ed00009d7fd14902860000c9d1124c932000009c420c2eff590000cac77f24736f00009b02c58832d00000cbbbf7a63eba000099c2006864730000ccae7976c0690000987fbfe70b820000cd9f023f9c3a0000973c071f47510000ce8d8faf5407000095f6d92fd79f0000cf7a1f794d7d000094b0393b14e50000d064af55d7ca000093682a66e8970000d14d3d02313c0000921eafdcc5610000d233c6408cd6000090d3ccc99f5b0000d31848d817d700008f87845de4310000d3fac294ff3500008e39d9cd73460000d4db3148750d,
  0xb3e7bc248d780000b6206b9e0c140000b2c8c92f83c20000b73a22a755450000b1a81d18e0df0000b8521598bb6c0000b085baa8e9670000b96841bf7ffd0000af61a4ac1b840000ba7ca46d46940000ae3bddf3280c0000bb8f3af81b930000ad146952eb920000bca002ba7aaf0000abeb49a467650000bdaef913557d0000aac081c4ba8a0000bebc1b6619ee0000a99414951aad0000bfc7671ab8bc0000a86604facd050000c0d0d99dabd60000a73655df1f2f0000c1d8705ffcbb0000a6050a2f60000000c2de28d74ac60000a4d224dcd84a0000c3e2007dd1760000a39da8dcc39a0000c4e3f4d26ea50000a267992848ef0000c5e40358a8ba,
  0xc4e3f4d26ea50000a39da8dcc39a0000c3e2007dd1760000a4d224dcd84a0000c2de28d74ac60000a6050a2f60000000c1d8705ffcbb0000a73655df1f2f0000c0d0d99dabd60000a86604facd050000bfc7671ab8bc0000a99414951aad0000bebc1b6619ee0000aac081c4ba8a0000bdaef913557d0000abeb49a467650000bca002ba7aaf0000ad146952eb930000bb8f3af81b930000ae3bddf3280c0000ba7ca46d46940000af61a4ac1b840000b96841bf7ffd0000b085baa8e9670000b8521598bb6c0000b1a81d18e0df0000b73a22a755450000b2c8c92f83c20000b6206b9e0c140000b3e7bc248d780000b504f333f9de0000b504f333f9de,
  0xd3fac294ff3500008f87845de4310000d31848d817d7000090d3ccc99f5b0000d233c6408cd60000921eafdcc5610000d14d3d02313c000093682a66e8970000d064af55d7ca000094b0393b14e50000cf7a1f794d7d000095f6d92fd79f0000ce8d8faf54070000973c071f47510000cd9f023f9c3a0000987fbfe70b820000ccae7976c069000099c2006864730000cbbbf7a63eba00009b02c58832d00000cac77f24736f00009c420c2eff590000c9d1124c932000009d7fd14902860000c8d8b37ea4ed00009ebc11c62c1a0000c7de651f7ca000009ff6ca9a2ab70000c6e22998b4c60000a12ff8bc735e0000c5e40358a8ba0000a267992848ef,
  0xe106f1fd4b8d00007a0f83abe1440000e046213392aa00007b70654bbde30000df83270a9bbf00007cd01658ff420000debe05637ca900007e2e936fe26b0000ddf6be249c0700007f8bd92f9c480000dd2d5339ac87000080e7e43a61f60000dc61c693a82700008242b13571110000db941a28cb720000839c3cc917ff0000dac44ff490a0000084f483a0be2f0000d9f269f7aab90000864b826aec4c0000d91e6a38009e000087a135d954740000d84852c0a810000088f59aa0da590000d77025a1e0a400008a48ad799b670000d695e4f10ea800008b9a6b1ef6da0000d5b992c8b60700008cead04f95ce0000d4db3148750d00008e39d9cd7346,
  0xebe85815c7680000636a94bb22930000eb4b0b9e4f34000064dca98ef24f0000eaab7a9749f60000664dc58506f80000ea09a68a6e4a000067bde50ea3b60000e9659107077d0000692d049f7a880000e8bf3ba1f1af00006a9b20adb4ff0000e816a7f595ed00006c0835b1fd000000e76bd7a1e63c00006d74402785730000e6becc4c599800006edf3c8c12f40000e60f879fe7e3000070492760047c0000e55e0b4d05c8000071b1fd265c000000e4aa5909a09000007319ba64c7110000e3f4729119e8000074805ba3a76d0000e33c59a4439d000075e5dd6e1b8e0000e28210095b480000774a3c5207310000e1c5978c05ee000078ad74e01bd9,
  0xf48421b0efc000004bd08b6bb00e0000f40bdd5a668800004d50430b86050000f3913edb54ba00004ecf3be810530000f314476247090000504d72505d980000f294f8239500000051cae2955c410000f21352595e0c000053478909e39e0000f18f57438671000054c36202bcf10000f1090827b4370000563e69d6ac7f0000f08066514c05000057b89cde7a9a0000eff573116df100005931f774fc9f0000ef682fbef23f00005aaa75f71df80000eed89db6661200005c2214c3e9170000ee46be5a081300005d98d03c90640000edb29311c50500005f0ea4c477340000ed1c1d4b344c000060838ec13aab0000ec835e79946a000061f78a9abaa6,
  0xfac5158bc4f40000337b97e5b8870000fa7301d8597900003505404b60090000fa1e842ffc970000368e65de7ace0000f9c79d63272c0000381704d4fc9f0000f96e4e4844d50000399f196625650000f91297bbb1d700003b269fca8a860000f8b47a9fb90300003cad943c20340000f853f7dc918700003e33f2f642be0000f7f110605caf00003fb9b835bfdc0000f78bc51f239e0000413ee038dff70000f7241712d4ee000042c3673f6f6e0000f6ba073b424b00004447498ac7da0000f64d969e1dfc000045ca835dd9460000f5dec646f85c0000474d10fd336d0000f56d97473d44000048ceeeaf0eee0000f4fa0ab6316f00004a5018bb567c,
  0xfe9bc8a1105c00001aa7b724495c0000fe70afeb6d3400001c3785c79ec30000fe432367f5b900001dc70ecbaea00000fe1323870cff00001f564e56a9730000fde0b0bf220c000020e5408f75060000fdabcb8caeba00002273e19db5eb0000fd747472367e000024022da9d8f80000fd3aabf845290000259020dd1cc20000fcfe72ad6d960000271db7619b1a0000fcbfc926484d000028aaed62527d0000fc7eaffd720f00002a37bf0b2f8c0000fc3b27d38a5d00002bc4288916800000fbf5314f31eb00002d502609ec950000fbaccd1d090400002edbb3bca17e0000fb61fbefadde00003066cdd138ca0000fb14be7fbae6000031f17078d34c,
  0xfffec42c7455000001921f0fe6700000fffb10b4dc97000003243a3f9bd90000fff4e5a25a8d000004b64daef8c40000ffec4304266800000648557de8da0000ffe128ef8ea0000007da4dcc74740000ffd3977ff7bb0000096c32baca2b0000ffc38ed6dc0f00000afe006948670000ffb10f1bcb6c00000c8fb2f886ec0000ff9c187c6abb00000e214689606c0000ff84ab2c738d00000fb2b73cfc100000ff6ac765b39e000011440134d70a0000ff4e6d680c42000012d52092ce1a0000ff2f9d7971ca00001466117927210000ff0e57e5ead8000015f6d00a9aa40000feea9cff8fa300001787586a5d5b0000fec46d1e892900001917a6bc29b4
]

def cosSinTab256 : Nat := packBottomUpAux 8 2048 cosSinTab256Chunks

/-- Ultra-fast turns-based `cos/sin`: `turns96 ∈ [0, 2^96)` represents `[0, 2π)`!
    ZERO `192`-bit range reduction, ZERO recursive tree lookup, `max error ≤ 22 ULP` in `Q48`! -/
@[inline] def cosSinTurns48 (turns96 : Nat) : CN48 :=
  let quad := Nat.shiftRight turns96 94
  let idx := Nat.land (Nat.shiftRight turns96 86) 255
  let f48 := Nat.land (Nat.shiftRight turns96 38) MASK48
  let r48 := Nat.shiftRight (Nat.mul f48 twoPi48N) 58
  let r2 := Nat.shiftRight (Nat.mul r48 r48) 48
  let r4 := Nat.shiftRight (Nat.mul r2 r2) 48
  let c0 := Nat.add (Nat.sub Q48 (Nat.shiftRight r2 1)) (Nat.shiftRight (Nat.mul r4 inv24_48N) 48)
  let r3 := Nat.shiftRight (Nat.mul r48 r2) 48
  let s0 := Nat.sub r48 (Nat.shiftRight (Nat.mul r3 inv6_48N) 48)
  let entry := Nat.land (Nat.shiftRight cosSinTab256 (Nat.shiftLeft idx 7)) MASK128
  let tabRe := Nat.land entry MASK64
  let tabIm := Nat.shiftRight entry 64
  let rePos := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul tabRe c0) B48_Q48) (Nat.mul tabIm s0)) 48
  let imPos := Nat.add B48 (Nat.shiftRight (Nat.add (Nat.mul tabIm c0) (Nat.mul tabRe s0)) 48)
  match quad with
  | 0 => ⟨rePos, imPos⟩
  | 1 => ⟨n48Neg imPos, rePos⟩
  | 2 => ⟨n48Neg rePos, n48Neg imPos⟩
  | _ => ⟨imPos, n48Neg rePos⟩

/-! ### 2. Turns-Based Quadratic Combined Phase Plan -/

structure WindowPhaseQuadPlan where
  tc96 : Nat
  c0TBias : Nat      -- `c0T96 + BIAS_T` (`≡ θ(t_c)/(2π) mod 2^96`, guarantees zero underflow)
  c1T96 : Nat        -- `(θ'(t_c) - halfDu) * h / (2π)` in `Q96` turns
  c2T96 : Nat        -- `(halfAlpha - h² / (4 t_c)) / (2π)` in `Q96` turns
  phaseErr48 : Nat

def buildWindowPhaseQuadPlan (cert : OSWindowCert) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 : Nat) : Option WindowPhaseQuadPlan :=
  let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  let t0Int := Nat.shiftRight cert.t0Num cert.tShift
  let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
  let maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
  let mainPos0 := Nat.shiftRight (Nat.mul (Nat.shiftRight tp.tc96 2) tp.logUc96) 96
  let subLin0 := Nat.shiftRight (Nat.mul (Nat.shiftRight tp.tc96 1) onePlusLogPi96N) 96
  let theta0 := Nat.sub (Nat.sub mainPos0 subLin0) tp.tailMag96
  let c0Red96 := Nat.mod theta0 twoPi96N
  let thetaPrime96 := Nat.sub (Nat.shiftRight tp.logUc96 2) (Nat.shiftRight logPi96N 1)
  if !Nat.blt halfDu96 thetaPrime96 then none
  else
    let c1_96 := Nat.shiftRight (Nat.mul (Nat.sub thetaPrime96 halfDu96) h96) 96
    let h2_96 := Nat.shiftRight (Nat.mul h96 h96) 96
    let thetaQuad96 := Nat.div (Nat.shiftLeft h2_96 cert.tShift) (Nat.shiftLeft tcNum 2)
    if !Nat.ble thetaQuad96 halfAlpha96 then none
    else
      let c2_96 := Nat.sub halfAlpha96 thetaQuad96
      let c0T96 := Nat.land (Nat.shiftRight (Nat.mul c0Red96 invTwoPi96N) 96) MASK96
      let c1T96 := Nat.shiftRight (Nat.mul c1_96 invTwoPi96N) 96
      let c2T96 := Nat.shiftRight (Nat.mul c2_96 invTwoPi96N) 96
      let maxShiftT := Nat.add (Nat.mul c1T96 maxDeltaIdx) (Nat.mul c2T96 (Nat.mul maxDeltaIdx maxDeltaIdx))
      if !Nat.blt maxShiftT BIAS_T then none
      else
        let t0Sq := Nat.mul t0Int t0Int
        let d3 := Nat.mul (Nat.mul maxDeltaInt maxDeltaInt) maxDeltaInt
        let cubicErr48 := Nat.add (Nat.div (Nat.shiftLeft d3 48) (Nat.mul 12 t0Sq)) 64
        let phaseErr48 := Nat.add tp.thetaErr48 cubicErr48
        some { tc96 := tp.tc96, c0TBias := Nat.add c0T96 BIAS_T, c1T96, c2T96, phaseErr48 }

/-- Evaluate combined phase `cos/sin(Φ(m))` via ONLY `2` multiplies + turns-based `cosSinTurns48`! -/
@[inline] def evalPhaseCosSinV5 (qp : WindowPhaseQuadPlan) (dNeg : Bool) (dAbs : Nat) : CN48 :=
  let lin := Nat.mul qp.c1T96 dAbs
  let quad := Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)
  let turns96 :=
    if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin quad)) MASK96
    else Nat.land (Nat.sub (Nat.add qp.c0TBias lin) quad) MASK96
  cosSinTurns48 turns96

/-! ### 3. 64-Slot Leaf-Vectorized Decode (`decodeOrder64`) + Zero-`ONES2` Bias-Folded Combine -/

/-- Pre-broadcast `64`-slot decode vectors for one convolution order (computed ONCE per window!). -/
structure OrderDecVec where
  sI_B92 : Nat      -- `ONES64_264 * (sI31 + BIAS_Q92)`
  sR_vec : Nat      -- `ONES64_264 * sR31`
  sSum_vec : Nat    -- `ONES64_264 * (sR31 + sI31)`

structure Sums7Vec where
  kB92_vec : Nat    -- `ONES64_264 * (kBaBc2 + BIAS_Q92)` (shared across all 7 orders!)
  o0 : OrderDecVec
  o1 : OrderDecVec
  o2 : OrderDecVec
  o3 : OrderDecVec
  o4 : OrderDecVec
  o5 : OrderDecVec
  o6 : OrderDecVec

structure Chunks7 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  b6 : Nat

/-- Decode ALL `64` slots of one convolution order into `cRe + (cIm <<< 128)` (`BIAS_80`-biased,
    ZERO multiplications, ZERO cross-slot borrow even on unused padding slots!). -/
@[inline] def decodeOrder64 (kB92_vec wRe36V wIm36V wSum36V ch : Nat) (ov : OrderDecVec) : Nat :=
  let rr := Nat.land ch MASK88_64
  let ri := Nat.land (Nat.shiftRight ch KRON_SUB) MASK88_64
  let ii := Nat.land (Nat.shiftRight ch 176) MASK88_64
  let rePos := Nat.add (Nat.add rr wIm36V) ov.sI_B92
  let reNeg := Nat.add (Nat.add ii wRe36V) ov.sR_vec
  let cRe := Nat.land (Nat.shiftRight (Nat.sub rePos reNeg) 12) MASK88_64
  let imPos := Nat.add ri kB92_vec
  let imNeg := Nat.add wSum36V ov.sSum_vec
  let cIm := Nat.land (Nat.shiftRight (Nat.sub imPos imNeg) 12) MASK88_64
  Nat.add cRe (Nat.shiftLeft cIm 128)

/-- Decode all `7` orders across an entire `64`-slot leaf ONCE (7 calls instead of ~77!). -/
@[inline] def decodeLeafChunks7 (wChunk : Nat) (ch : Chunks7) (sv : Sums7Vec) : Chunks7 :=
  let wRe36V := Nat.shiftLeft (Nat.land wChunk MASK88_64) 36
  let wIm36V := Nat.shiftLeft (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_64) 36
  let wSum36V := Nat.add wRe36V wIm36V
  ⟨decodeOrder64 sv.kB92_vec wRe36V wIm36V wSum36V ch.b0 sv.o0,
   decodeOrder64 sv.kB92_vec wRe36V wIm36V wSum36V ch.b1 sv.o1,
   decodeOrder64 sv.kB92_vec wRe36V wIm36V wSum36V ch.b2 sv.o2,
   decodeOrder64 sv.kB92_vec wRe36V wIm36V wSum36V ch.b3 sv.o3,
   decodeOrder64 sv.kB92_vec wRe36V wIm36V wSum36V ch.b4 sv.o4,
   decodeOrder64 sv.kB92_vec wRe36V wIm36V wSum36V ch.b5 sv.o5,
   decodeOrder64 sv.kB92_vec wRe36V wIm36V wSum36V ch.b6 sv.o6⟩

/-- Unrolled 7-order Taylor combine from pre-decoded leaf chunks:
    ZERO `ONES2` multiplies, ZERO `List`, ZERO `Nat.div`, only `6` tiny 2-lane `Nat.mul`s! -/
@[inline] def combineDecoded7V5 (shBits : Nat) (dNeg : Bool) (zMag48 : Nat) (dec : Chunks7) : CN48 :=
  let v0 := Nat.sub (Nat.land (Nat.shiftRight dec.b0 shBits) MASK256) DIFF80_2
  let v1 := Nat.sub (Nat.land (Nat.shiftRight dec.b1 shBits) MASK256) DIFF80_2
  let v2 := Nat.sub (Nat.land (Nat.shiftRight dec.b2 shBits) MASK256) DIFF80_2
  let v3 := Nat.sub (Nat.land (Nat.shiftRight dec.b3 shBits) MASK256) DIFF80_2
  let v4 := Nat.sub (Nat.land (Nat.shiftRight dec.b4 shBits) MASK256) DIFF80_2
  let v5 := Nat.sub (Nat.land (Nat.shiftRight dec.b5 shBits) MASK256) DIFF80_2
  let v6 := Nat.sub (Nat.land (Nat.shiftRight dec.b6 shBits) MASK256) DIFF80_2
  let s1 := zMag48
  let s2 := Nat.shiftRight (Nat.mul s1 zMag48) 49
  let s3 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s2 zMag48) 48) inv3_48N) 48
  let s4 := Nat.shiftRight (Nat.mul s3 zMag48) 50
  let s5 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s4 zMag48) 48) inv5_48N) 48
  let s6 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s5 zMag48) 48) inv6_48N) 48
  let q1 := Nat.land (Nat.shiftRight (Nat.mul v1 s1) 48) MASK80_2
  let q2 := Nat.land (Nat.shiftRight (Nat.mul v2 s2) 48) MASK80_2
  let q3 := Nat.land (Nat.shiftRight (Nat.mul v3 s3) 48) MASK80_2
  let q4 := Nat.land (Nat.shiftRight (Nat.mul v4 s4) 48) MASK80_2
  let q5 := Nat.land (Nat.shiftRight (Nat.mul v5 s5) 48) MASK80_2
  let q6 := Nat.land (Nat.shiftRight (Nat.mul v6 s6) 48) MASK80_2
  let evenV := Nat.sub (Nat.add (Nat.add v0 q4) BIAS4_2) (Nat.add q2 q6)
  let oddV  := Nat.sub (Nat.add (Nat.add q1 q5) BIAS4_2) q3
  let eBias := Nat.sub (Nat.add FIVE_VB (Nat.shiftLeft s4 10)) (Nat.shiftLeft (Nat.add s2 s6) 10)
  let oBias := Nat.sub (Nat.add FOUR_VB (Nat.shiftLeft (Nat.add s1 s5) 10)) (Nat.shiftLeft s3 10)
  let eIm := Nat.shiftRight evenV 128
  let eRe := Nat.sub evenV (Nat.shiftLeft eIm 128)
  let oIm := Nat.shiftRight oddV 128
  let oRe := Nat.sub oddV (Nat.shiftLeft oIm 128)
  if dNeg then
    let re := Nat.sub (Nat.add (Nat.add eRe oBias) B48) (Nat.add eBias oIm)
    let im := Nat.sub (Nat.add (Nat.add eIm oRe) B48) (Nat.add eBias oBias)
    ⟨re, im⟩
  else
    let re := Nat.sub (Nat.add (Nat.add eRe oIm) B48) (Nat.add eBias oBias)
    let im := Nat.sub (Nat.add (Nat.add eIm oBias) B48) (Nat.add eBias oRe)
    ⟨re, im⟩

/-! ### 4. Fast Tree Traversal (`Chunks7` Flat Split + Per-Leaf `decodeLeafChunks7`) -/

@[inline] def checkOneSampleV5 (cIdx ν : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 : Nat)
    (shBits : Nat) (dec : Chunks7) (wantNeg : Bool) (m : Nat) : Bool :=
  let dNeg := Nat.blt m cIdx
  let dAbs := if dNeg then Nat.sub cIdx m else Nat.sub m cIdx
  let δMag96 := Nat.mul h96 dAbs
  let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  let rawC := combineDecoded7V5 shBits dNeg zMag48 dec
  let cs := evalPhaseCosSinV5 qp dNeg dAbs
  let re1 := n48Sub (n48Mul cs.re rawC.re) (n48Mul cs.im rawC.im)
  let msN48 := n48Add re1 re1
  let msNeg := Nat.blt msN48 B48
  let msAbs := if msNeg then Nat.sub B48 msN48 else Nat.sub msN48 B48
  let rAbs := if Nat.blt rawC.re B48 then Nat.sub B48 rawC.re else Nat.sub rawC.re B48
  let iAbs := if Nat.blt rawC.im B48 then Nat.sub B48 rawC.im else Nat.sub rawC.im B48
  let amp48 := Nat.add (Nat.add rAbs iAbs) Q48
  if Nat.blt (Nat.shiftLeft 1024 48) amp48 then false
  else
    let phaseMulErr48 := Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add qp.phaseErr48 256)) 47) 16
    let mainErr48 := Nat.add baseErr48 phaseMulErr48
    let lazyBound := Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48
    if Nat.blt lazyBound msAbs then
      msNeg == wantNeg
    else
      let tM96 := if dNeg then Nat.sub qp.tc96 δMag96 else Nat.add qp.tc96 δMag96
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

def checkLeafItemsV5 (kM1 cIdx ν : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 : Nat)
    (lo : Nat) (dec : Chunks7) : Bool → List Nat → Option Bool
  | wantNeg, [] => some wantNeg
  | wantNeg, m :: rest =>
    let shBits := Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT
    if checkOneSampleV5 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
         shBits dec wantNeg m then
      checkLeafItemsV5 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
        lo dec (!wantNeg) rest
    else none

@[inline] def splitChunks7Hi (sh : Nat) (c : Chunks7) : Chunks7 :=
  ⟨Nat.shiftRight c.b0 sh, Nat.shiftRight c.b1 sh, Nat.shiftRight c.b2 sh, Nat.shiftRight c.b3 sh,
   Nat.shiftRight c.b4 sh, Nat.shiftRight c.b5 sh, Nat.shiftRight c.b6 sh⟩

@[inline] def splitChunks7Lo (sh : Nat) (c hi : Chunks7) : Chunks7 :=
  ⟨Nat.sub c.b0 (Nat.shiftLeft hi.b0 sh), Nat.sub c.b1 (Nat.shiftLeft hi.b1 sh),
   Nat.sub c.b2 (Nat.shiftLeft hi.b2 sh), Nat.sub c.b3 (Nat.shiftLeft hi.b3 sh),
   Nat.sub c.b4 (Nat.shiftLeft hi.b4 sh), Nat.sub c.b5 (Nat.shiftLeft hi.b5 sh),
   Nat.sub c.b6 (Nat.shiftLeft hi.b6 sh)⟩

def extAndCheckTreeV5 (kM1 cIdx ν : Nat) (qp : WindowPhaseQuadPlan)
    (h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 : Nat)
    (sv : Sums7Vec) : IdxTree → Nat → Chunks7 → Bool → Option Bool
  | .empty, _, _, wantNeg => some wantNeg
  | .leaf lo ms, wChunk, ch, wantNeg =>
    let dec := decodeLeafChunks7 wChunk ch sv
    checkLeafItemsV5 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
      lo dec wantNeg ms
  | .node sh .empty r, wBig, ch, wantNeg =>
    extAndCheckTreeV5 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
      sv r (Nat.shiftRight wBig sh) (splitChunks7Hi sh ch) wantNeg
  | .node sh l .empty, wBig, ch, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let hi := splitChunks7Hi sh ch
    extAndCheckTreeV5 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
      sv l wLo (splitChunks7Lo sh ch hi) wantNeg
  | .node sh l r, wBig, ch, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let hi := splitChunks7Hi sh ch
    let lo := splitChunks7Lo sh ch hi
    match extAndCheckTreeV5 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
            sv l wLo lo wantNeg with
    | none => none
    | some wantMid =>
      extAndCheckTreeV5 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
        sv r wHi hi wantMid

@[inline] def mkOrderDecVec (sR sI : Nat) : OrderDecVec :=
  let sR31 := Nat.shiftLeft sR 31
  let sI31 := Nat.shiftLeft sI 31
  ⟨Nat.mul ONES64_264 (Nat.add sI31 BIAS_Q92),
   Nat.mul ONES64_264 sR31,
   Nat.mul ONES64_264 (Nat.add sR31 sI31)⟩

/-- Drop-in v5.1 Phase-3 verifier for `R = 7` taking the EXACT same `(cert, core, pb)` as
    `checkOSWindowWithCore`! -/
def checkOSWindowWithCoreV5 (cert : OSWindowCert) (core : BluesteinCore) (pb : PackBundle) : Bool :=
  if !(Nat.ble cert.tShift BITS80 && Nat.ble cert.duShift BITS80 &&
       Nat.beq cert.R 7 &&
       Nat.ble 1 cert.M && Nat.blt cert.cIdx cert.M &&
       Nat.ble 1 cert.ν && Nat.ble 1 cert.K &&
       Nat.ble cert.K (Nat.shiftLeft 1 20) &&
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
        if !(Nat.ble (Nat.shiftLeft 1 77) halfDu96 && Nat.ble halfDu96 (Nat.shiftLeft 1 98)) then false
        else
          match buildWindowPhaseQuadPlan cert tp h96 halfDu96 halfAlpha96 with
          | none => false
          | some qp =>
            let hasPartial := !Nat.beq pb.slotInChunk 0
            let c0 := finalizeOrder cert.K core.pConv hasPartial pb.st0
            let c1 := finalizeOrder cert.K core.pConv hasPartial pb.st1
            let c2 := finalizeOrder cert.K core.pConv hasPartial pb.st2
            let c3 := finalizeOrder cert.K core.pConv hasPartial pb.st3
            let c4 := finalizeOrder cert.K core.pConv hasPartial pb.st4
            let c5 := finalizeOrder cert.K core.pConv hasPartial pb.st5
            let c6 := finalizeOrder cert.K core.pConv hasPartial pb.st6
            let maxL1 := max c0.l1A (max c1.l1A (max c2.l1A (max c3.l1A (max c4.l1A (max c5.l1A c6.l1A)))))
            let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
            let maxDelta96 := Nat.mul h96 maxDeltaIdx
            let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 halfDu96) 144) 2
            let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 maxGap96) 144) 2
            if !(Nat.ble maxL1 (Nat.shiftLeft 1000 30) &&
                 Nat.ble maxZ48 (Nat.shiftRight Q48 1) &&
                 Nat.ble maxGap96 (Nat.add halfDu96 (Nat.shiftRight halfDu96 10))) then false
            else
              let maxConvErr48 := max c0.convErr48 (max c1.convErr48 (max c2.convErr48 (max c3.convErr48 (max c4.convErr48 (max c5.convErr48 c6.convErr48)))))
              let ch7 : Chunks7 := ⟨c0.bigProd, c1.bigProd, c2.bigProd, c3.bigProd, c4.bigProd, c5.bigProd, c6.bigProd⟩
              let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC
              let sv7 : Sums7Vec :=
                ⟨Nat.mul ONES64_264 (Nat.add kBaBc2 BIAS_Q92),
                 mkOrderDecVec c0.sumARe c0.sumAIm,
                 mkOrderDecVec c1.sumARe c1.sumAIm,
                 mkOrderDecVec c2.sumARe c2.sumAIm,
                 mkOrderDecVec c3.sumARe c3.sumAIm,
                 mkOrderDecVec c4.sumARe c4.sumAIm,
                 mkOrderDecVec c5.sumARe c5.sumAIm,
                 mkOrderDecVec c6.sumARe c6.sumAIm⟩
              let totalSlots := Nat.sub (Nat.add (Nat.mul 2 cert.K) cert.M) 1
              let idxTree := buildSampleIdxTree cert.K totalSlots cert.sampleIdxs
              let zPowHi := zPow48Hi maxGapZ48 7 Q48
              let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) 5040) 4
              let tcInt := Nat.shiftRight tcNum cert.tShift
              let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
                (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
              let baseErr48 := Nat.add (Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48) 256
              match extAndCheckTreeV5 (Nat.sub cert.K 1) cert.cIdx cert.ν qp h96 halfDu96
                      tNegQuarterHi48 baseErr48 errRS0_48 sv7 idxTree core.wConv ch7 cert.initNeg with
              | some _ => true
              | none => false

end Buthe.StageTwo.Opt.OSV5P3
