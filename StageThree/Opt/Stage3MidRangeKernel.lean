import Opt.OSFFTKernel

namespace Buthe.Opt.Stage3MidRangeKernel

open Buthe.StageTwo.Opt.OSKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev Q40N     : Nat := 1099511627776
abbrev SEG_EXP  : Nat := 15
abbrev SEG_BITS : Nat := 32768
abbrev SEG_W    : Nat := 65536
abbrev INIT_LIM : Nat := 4096

@[inline] def pop32 (w : Nat) : Nat :=
  let w0 := Nat.land w 4294967295
  let w1 := Nat.add (Nat.land w0 1431655765) (Nat.land (Nat.shiftRight w0 1) 1431655765)
  let w2 := Nat.add (Nat.land w1 858993459) (Nat.land (Nat.shiftRight w1 2) 858993459)
  let w3 := Nat.land (Nat.add w2 (Nat.shiftRight w2 4)) 252645135
  Nat.land (Nat.shiftRight (Nat.mul w3 16843009) 24) 63

def popPow2 : Nat → Nat → Nat
  | 0, w => Nat.land w 1
  | n + 1, w =>
    if Nat.ble n 4 then
      let bits := Nat.shiftLeft 1 (Nat.add n 1)
      pop32 (Nat.land w (Nat.sub (Nat.shiftLeft 1 bits) 1))
    else
      let half := Nat.shiftLeft 1 n
      let mask := Nat.sub (Nat.shiftLeft 1 half) 1
      Nat.add (popPow2 n (Nat.land w mask)) (popPow2 n (Nat.shiftRight w half))

@[inline] def oddMultMaskSeg (segStart mBits d : Nat) : Nat :=
  if Nat.blt d 3 || Nat.beq (Nat.land d 1) 0 || Nat.beq mBits 0 then 0
  else
    let d2 := Nat.mul d d
    let s1 := Nat.add segStart 1
    let minVal := if Nat.ble d2 s1 then s1 else d2
    let q0 := Nat.div (Nat.add minVal (Nat.sub d 1)) d
    let q := if Nat.beq (Nat.land q0 1) 0 then Nat.add q0 1 else q0
    let firstOdd := Nat.mul q d
    let j0 := Nat.shiftRight (Nat.sub firstOdd s1) 1
    if Nat.ble mBits j0 then 0
    else
      let cnt := Nat.add (Nat.div (Nat.sub (Nat.sub mBits 1) j0) d) 1
      let geo := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul cnt d)) 1)
                         (Nat.sub (Nat.shiftLeft 1 d) 1)
      Nat.shiftLeft geo j0

def buildSegCompMask (segStart mBits : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => buildSegCompMask segStart mBits ds (Nat.lor acc (oddMultMaskSeg segStart mBits d))

def buildAllOddMaskAux (mBits : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, d, acc =>
    buildAllOddMaskAux mBits rem (Nat.add d 2) (Nat.lor acc (oddMultMaskSeg 0 mBits d))

def smallCompMask4096 : Nat := buildAllOddMaskAux 2048 31 3 0

structure LogPair where
  lo : Nat
  hi : Nat

@[inline] def logStep40 (lgLo lgHi B W : Nat) : LogPair :=
  let uLo := Nat.div (Nat.shiftLeft W 40) B
  let uHi := Nat.add uLo 1
  let u2Lo := Nat.shiftRight (Nat.mul uLo uLo) 40
  let u2Hi := Nat.add (Nat.shiftRight (Nat.mul uHi uHi) 40) 1
  let u3Lo := Nat.shiftRight (Nat.mul u2Lo uLo) 40
  let u3Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi uHi) 40) 1
  let u4Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi u2Hi) 40) 1
  let dLoPos := Nat.add uLo (Nat.div u3Lo 3)
  let dLoNeg := Nat.add (Nat.shiftRight (Nat.add u2Hi 1) 1) (Nat.shiftRight (Nat.add u4Hi 3) 2)
  let lgLo' := Nat.sub (Nat.add lgLo dLoPos) dLoNeg
  let lgHi' := Nat.sub (Nat.add (Nat.add lgHi uHi) (Nat.div (Nat.add u3Hi 2) 3)) (Nat.shiftRight u2Lo 1)
  ⟨lgLo', lgHi'⟩

def smallLog96 : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.ble n 1 then 0
    else if Nat.beq (Nat.land n 1) 0 then Nat.add log2_96 (smallLog96 fuel (Nat.shiftRight n 1))
    else if Nat.beq (Nat.mod n 3) 0 then Nat.add log3_96 (smallLog96 fuel (Nat.div n 3))
    else if Nat.beq (Nat.mod n 5) 0 then Nat.add log5_96 (smallLog96 fuel (Nat.div n 5))
    else if Nat.beq (Nat.mod n 7) 0 then Nat.add log7_96 (smallLog96 fuel (Nat.div n 7))
    else if Nat.beq (Nat.mod n 11) 0 then Nat.add log11_96 (smallLog96 fuel (Nat.div n 11))
    else if Nat.beq (Nat.mod n 13) 0 then Nat.add log13_96 (smallLog96 fuel (Nat.div n 13))
    else if Nat.beq (Nat.mod n 17) 0 then Nat.add log17_96 (smallLog96 fuel (Nat.div n 17))
    else if Nat.beq (Nat.mod n 19) 0 then Nat.add log19_96 (smallLog96 fuel (Nat.div n 19))
    else if Nat.beq (Nat.mod n 23) 0 then Nat.add log23_96 (smallLog96 fuel (Nat.div n 23))
    else if Nat.beq (Nat.mod n 29) 0 then Nat.add log29_96 (smallLog96 fuel (Nat.div n 29))
    else if Nat.beq (Nat.mod n 31) 0 then Nat.add log31_96 (smallLog96 fuel (Nat.div n 31))
    else 0

@[inline] def nextLog40 (n lgLo lgHi : Nat) : LogPair :=
  if Nat.ble n 32 then
    let lg96 := smallLog96 6 n
    ⟨Nat.shiftRight (Nat.sub lg96 6) 56, Nat.add (Nat.shiftRight (Nat.add lg96 6) 56) 1⟩
  else
    logStep40 lgLo lgHi (Nat.sub n 1) 1

structure PPEntry where
  pk   : Nat
  lgLo : Nat
  lgHi : Nat

def insertPP (item : PPEntry) : List PPEntry → List PPEntry
  | [] => [item]
  | hd :: tl =>
    if Nat.ble item.pk hd.pk then item :: hd :: tl
    else hd :: insertPP item tl

structure PowRes where
  psiLo : Nat
  psiHi : Nat
  pp    : List PPEntry

def addPowersAux (p lgLo lgHi initLim maxN : Nat) :
    Nat → Nat → Nat → Nat → List PPEntry → PowRes
  | 0, _, psiLo, psiHi, pp => ⟨psiLo, psiHi, pp⟩
  | fuel + 1, pk, psiLo, psiHi, pp =>
    if Nat.blt maxN pk then ⟨psiLo, psiHi, pp⟩
    else if Nat.ble pk initLim then
      addPowersAux p lgLo lgHi initLim maxN fuel (Nat.mul pk p)
        (Nat.add psiLo lgLo) (Nat.add psiHi lgHi) pp
    else
      addPowersAux p lgLo lgHi initLim maxN fuel (Nat.mul pk p)
        psiLo psiHi (insertPP ⟨pk, lgLo, lgHi⟩ pp)

structure InitState where
  psiLo     : Nat
  psiHi     : Nat
  lgLo      : Nat
  lgHi      : Nat
  oddPrimes : List Nat
  pp        : List PPEntry

def initSmallAux (compMask initLim maxN powFuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → List Nat → List PPEntry → InitState
  | 0, _, lgLo, lgHi, psiLo, psiHi, ops, pp =>
    ⟨psiLo, psiHi, lgLo, lgHi, ops, pp⟩
  | rem + 1, n, prevLo, prevHi, psiLo, psiHi, ops, pp =>
    match nextLog40 n prevLo prevHi with
    | ⟨lgLo, lgHi⟩ =>
      if !(Nat.ble lgLo lgHi) then
        ⟨0, 0, 0, 0, [], []⟩
      else
        let isP :=
          if Nat.beq n 2 then true
          else if Nat.beq (Nat.land n 1) 0 then false
          else Nat.beq (Nat.land (Nat.shiftRight compMask (Nat.shiftRight n 1)) 1) 0
        if isP then
          match addPowersAux n lgLo lgHi initLim maxN powFuel n psiLo psiHi pp with
          | ⟨psiLo', psiHi', pp'⟩ =>
            let ops' := if Nat.ble 3 n && Nat.ble (Nat.mul n n) maxN then n :: ops else ops
            initSmallAux compMask initLim maxN powFuel rem (Nat.add n 1) lgLo lgHi psiLo' psiHi' ops' pp'
        else
          initSmallAux compMask initLim maxN powFuel rem (Nat.add n 1) lgLo lgHi psiLo psiHi ops pp

def initSmall4096 (maxN : Nat) : InitState :=
  initSmallAux smallCompMask4096 INIT_LIM maxN 25 (Nat.sub INIT_LIM 1) 2 0 0 0 0 [] []

structure PopPPRes where
  pp    : List PPEntry
  psiLo : Nat
  psiHi : Nat

def popPPUpTo (hi : Nat) : List PPEntry → Nat → Nat → PopPPRes
  | [], lo, hiAcc => ⟨[], lo, hiAcc⟩
  | e :: rest, lo, hiAcc =>
    if Nat.ble e.pk hi then popPPUpTo hi rest (Nat.add lo e.lgLo) (Nat.add hiAcc e.lgHi)
    else ⟨e :: rest, lo, hiAcc⟩

structure WalkState where
  psiLo : Nat
  psiHi : Nat
  lgLo  : Nat
  lgHi  : Nat
  pp    : List PPEntry
  ok    : Bool

def stepLeaf (initLim checkFrom leafExp B compBits : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, ok⟩ =>
    if !ok then ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
    else if Nat.blt B initLim then ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
    else
      let nBits := Nat.shiftLeft 1 leafExp
      let W := Nat.shiftLeft nBits 1
      let B' := Nat.add B W
      let allOnes := Nat.sub (Nat.shiftLeft 1 nBits) 1
      let primeBits := Nat.sub allOnes (Nat.land compBits allOnes)
      let c := popPow2 leafExp primeBits
      match logStep40 lgLo lgHi B W with
      | ⟨lgLo', lgHi'⟩ =>
        match popPPUpTo B' pp (Nat.add psiLo (Nat.mul c lgLo)) (Nat.add psiHi (Nat.mul c lgHi')) with
        | ⟨pp', psiLo', psiHi'⟩ =>
          let strictOk := Nat.ble psiLo' psiHi' && Nat.ble lgLo' lgHi'
          if !strictOk then ⟨psiLo', psiHi', lgLo', lgHi', pp', false⟩
          else if Nat.blt B checkFrom then ⟨psiLo', psiHi', lgLo', lgHi', pp', true⟩
          else
            let dUp := Nat.sub psiHi' (Nat.shiftLeft B 40)
            let dDn := Nat.sub (Nat.shiftLeft B' 40) psiLo
            let okUp := Nat.ble (Nat.mul 2500 (Nat.mul dUp dUp))
                                (Nat.mul 2209 (Nat.shiftLeft B 80))
            let okDn := Nat.ble (Nat.mul 2500 (Nat.mul dDn dDn))
                                (Nat.mul 2209 (Nat.shiftLeft B' 80))
            ⟨psiLo', psiHi', lgLo', lgHi', pp', okUp && okDn⟩

def walkTree (initLim checkFrom leafExp : Nat) : Nat → Nat → Nat → WalkState → WalkState
  | 0, B, compBits, st => stepLeaf initLim checkFrom leafExp B compBits st
  | d + 1, B, compBits, st =>
    match st with
    | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
    | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
      let halfBits := Nat.shiftLeft 1 (Nat.add leafExp d)
      let halfW := Nat.shiftLeft halfBits 1
      let maskLo := Nat.sub (Nat.shiftLeft 1 halfBits) 1
      walkTree initLim checkFrom leafExp d (Nat.add B halfW) (Nat.shiftRight compBits halfBits)
        (walkTree initLim checkFrom leafExp d B (Nat.land compBits maskLo)
          ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩)

@[inline] def segLeafExp (segIdx : Nat) : Nat :=
  if Nat.beq segIdx 0 then 3
  else if Nat.beq segIdx 1 then 5
  else if Nat.blt segIdx 8 then 6
  else if Nat.blt segIdx 64 then 7
  else 8

def runOneSegment (oddPrimes : List Nat) (checkFrom segIdx : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
    let segStart := Nat.mul segIdx SEG_W
    let leafExp := segLeafExp segIdx
    let depth := Nat.sub SEG_EXP leafExp
    let compMask := buildSegCompMask segStart SEG_BITS oddPrimes 0
    walkTree INIT_LIM checkFrom leafExp depth segStart compMask
      ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩

def runSegmentsAux (oddPrimes : List Nat) (checkFrom : Nat) :
    Nat → Nat → WalkState → WalkState
  | 0, _, st => st
  | rem + 1, segIdx, st =>
    runSegmentsAux oddPrimes checkFrom rem (Nat.add segIdx 1)
      (runOneSegment oddPrimes checkFrom segIdx st)

def checkPsiBitmaskSieve (numSegs : Nat) : Bool :=
  if Nat.beq numSegs 0 || Nat.blt 256 numSegs then false
  else
    let maxN := Nat.mul numSegs SEG_W
    match initSmall4096 maxN with
    | ⟨psiLo, psiHi, lgLo, lgHi, oddPrimes, pp⟩ =>
      let st0 : WalkState := ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
      match runSegmentsAux oddPrimes 10000 numSegs 0 st0 with
      | ⟨_, _, _, _, _, ok⟩ => ok

theorem psiSieve_10000_2097152_ok : checkPsiBitmaskSieve 32 = true := by
  decide +kernel

end Buthe.Opt.Stage3MidRangeKernel
