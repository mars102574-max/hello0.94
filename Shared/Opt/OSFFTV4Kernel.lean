import Opt.OSFFTChunkedKernel

namespace Buthe.StageTwo.Opt.OSV4

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked

@[inline] def log1pInv96Fast (m : Nat) : Nat :=
  if Nat.ble 4096 m then
    let p1 := Nat.div (Nat.shiftLeft 1 96) m
    let p2 := Nat.div p1 m
    let p3 := Nat.div p2 m
    let p4 := Nat.div p3 m
    let p5 := Nat.div p4 m
    let p6 := Nat.div p5 m
    let p7 := Nat.div p6 m
    let p8 := Nat.div p7 m
    Nat.sub
      (Nat.add
        (Nat.sub
          (Nat.add
            (Nat.sub
              (Nat.add
                (Nat.sub p1 (Nat.div p2 2))
                (Nat.div p3 3))
              (Nat.div p4 4))
            (Nat.div p5 5))
          (Nat.div p6 6))
        (Nat.div p7 7))
      (Nat.div p8 8)
  else log1pInv96 m

@[inline] def fastSqrtNext (x prevS : Nat) : Option Nat :=
  if Nat.beq prevS 0 then some (Nat.sqrt x)
  else
    let s1 := Nat.shiftRight (Nat.add prevS (Nat.div x prevS)) 1
    if Nat.beq s1 0 then some (Nat.sqrt x)
    else
      let s2 := Nat.shiftRight (Nat.add s1 (Nat.div x s1)) 1
      let s3 :=
        if Nat.blt x (Nat.mul s2 s2) then Nat.sub s2 1
        else if Nat.ble (Nat.mul (Nat.add s2 1) (Nat.add s2 1)) x then Nat.add s2 1
        else s2
      if Nat.ble (Nat.mul s3 s3) x && Nat.blt x (Nat.mul (Nat.add s3 1) (Nat.add s3 1)) then
        some s3
      else if Nat.beq s2 0 then some (Nat.sqrt x)
      else
        let s4 := Nat.shiftRight (Nat.add s2 (Nat.div x s2)) 1
        let s5 :=
          if Nat.blt x (Nat.mul s4 s4) then Nat.sub s4 1
          else if Nat.ble (Nat.mul (Nat.add s4 1) (Nat.add s4 1)) x then Nat.add s4 1
          else s4
        if Nat.ble (Nat.mul s5 s5) x && Nat.blt x (Nat.mul (Nat.add s5 1) (Nat.add s5 1)) then
          some s5
        else some (Nat.sqrt x)

@[inline] def directFreqEntryV4 (tcNum tShift n prevLg prevSqrt : Nat) : Option (FreqEntry × Nat) :=
  if Nat.beq n 1 then some (⟨0, CN48.one⟩, Nat.shiftLeft 1 48)
  else
    let lg := if Nat.ble n 32 then directSmallLog96 6 n else Nat.add prevLg (log1pInv96Fast (Nat.sub n 1))
    match fastSqrtNext (Nat.shiftLeft n 96) prevSqrt with
    | none => none
    | some s =>
      let invSq48 := Nat.div (Nat.shiftLeft 1 96) s
      let ang96 := Nat.shiftRight (Nat.mul tcNum lg) tShift
      some (⟨lg, scaleCN48 (cosSinNeg48 ang96) invSq48⟩, s)

def sieveDirectStepsV4 (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 : Nat) : Nat → SieveState → Nat → Option (SieveState × Nat)
  | 0, st, prevS => some (st, prevS)
  | count + 1, st, prevS =>
    match directFreqEntryV4 tcNum tShift st.n st.prevLg prevS with
    | none => none
    | some (e, sNew) =>
      match advanceBinPack du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
      | none => none
      | some (kRem1, uk96_1, _, cur1, pb1) =>
        let x48 :=
          if Nat.ble uk96_1 e.lg then
            Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk96_1) invHalfDu48) 96)
          else
            Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96_1 e.lg) invHalfDu48) 96)
        let cur2 := cur1.addTerm R x48 e.rot
        let st1 : SieveState :=
          { n := Nat.add st.n 1, prevLg := e.lg, kRem := kRem1, uk96 := uk96_1,
            nonempty := true, cur := cur2, pb := pb1 }
        sieveDirectStepsV4 tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st1 sNew

def checkSieveChunkV4 (tcNum tShift R beta96 : Nat) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat) (stIn stOut : SieveState) : Bool :=
  match sieveDirectStepsV4 tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => false
  | some (st, _) => sieveStateBeq st stOut

def bluesteinCoreBeq (a b : BluesteinCore) : Bool :=
  Nat.beq a.K b.K &&
  Nat.beq a.M b.M &&
  Nat.beq a.cIdx b.cIdx &&
  Nat.beq a.beta96 b.beta96 &&
  cn48Beq a.step2Neg b.step2Neg &&
  Nat.beq a.pConv b.pConv &&
  Nat.beq a.wConv b.wConv

def checkBluesteinCore (alpha96 K M cIdx : Nat) (coreOut : BluesteinCore) : Bool :=
  match buildBluesteinCore alpha96 K M cIdx with
  | none => false
  | some core => bluesteinCoreBeq core coreOut

@[inline] def decodeSlotV4 (kBaBc2 sR31 sI31 wRe36 wIm36 raw264 : Nat) : CN48 :=
  let rr := Nat.land raw264 KRON_MASK88
  let ri := Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88
  let ii := Nat.shiftRight raw264 176
  let rePos := Nat.add (Nat.add (Nat.add rr sI31) wIm36) B48_Q60
  let reNeg := Nat.add (Nat.add ii sR31) wRe36
  let cRe := Nat.shiftRight (Nat.sub rePos reNeg) 12
  let imPos := Nat.add (Nat.add ri kBaBc2) B48_Q60
  let imNeg := Nat.add (Nat.add sR31 sI31) (Nat.add wRe36 wIm36)
  let cIm := Nat.shiftRight (Nat.sub imPos imNeg) 12
  ⟨cRe, cIm⟩

def extractCombineOrdersV4 (shBits kBaBc2 wRe36 wIm36 : Nat) (zNeg : Bool) (zMag48 : Nat) :
    Nat → Bool → Nat → Nat → Nat → List Nat → List (Nat × Nat) → CN48
  | _, _, _, accRe, accIm, [], _ => ⟨accRe, accIm⟩
  | _, _, _, accRe, accIm, _, [] => ⟨accRe, accIm⟩
  | r, sNeg, sMag, accRe, accIm, ch :: chs, (sR31, sI31) :: ss =>
    let raw := Nat.land (Nat.shiftRight ch shBits) KRON_MASK264
    let c := decodeSlotV4 kBaBc2 sR31 sI31 wRe36 wIm36 raw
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
    extractCombineOrdersV4 shBits kBaBc2 wRe36 wIm36 zNeg zMag48
      (Nat.add r 1) sNegNext sMagNext (n48Add accRe dRe) (n48Add accIm dIm) chs ss

@[inline] def checkOneSampleV4 (cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums31 : List (Nat × Nat)) (shBits : Nat) (wChunk : Nat) (chunks : List Nat)
    (wantNeg : Bool) (m : Nat) : Bool :=
  let wRaw := Nat.land (Nat.shiftRight wChunk shBits) KRON_MASK264
  let wRe := Nat.land wRaw KRON_MASK88
  let wIm := Nat.shiftRight wRaw KRON_SUB
  let dNeg := Nat.blt m cIdx
  let dAbs := if dNeg then Nat.sub cIdx m else Nat.sub m cIdx
  let δMag96 := Nat.mul h96 dAbs
  let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  let rawC := extractCombineOrdersV4 shBits kBaBc2 (Nat.shiftLeft wRe 36) (Nat.shiftLeft wIm 36) dNeg zMag48 0 false Q48 B48 B48 chunks orderSums31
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

def checkLeafItemsV4 (kM1 cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums31 : List (Nat × Nat)) (lo wChunk : Nat) (chunks : List Nat) :
    Bool → List Nat → Option Bool
  | wantNeg, [] => some wantNeg
  | wantNeg, m :: rest =>
    let shBits := Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT
    if checkOneSampleV4 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
         orderSums31 shBits wChunk chunks wantNeg m then
      checkLeafItemsV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums31 lo wChunk chunks (!wantNeg) rest
    else none

def extAndCheckTreeV4 (kM1 cIdx ν : Nat) (tp : WindowThetaPlan)
    (h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat)
    (orderSums31 : List (Nat × Nat)) :
    IdxTree → Nat → List Nat → Bool → Option Bool
  | .empty, _, _, wantNeg => some wantNeg
  | .leaf lo ms, wChunk, bigs, wantNeg =>
    checkLeafItemsV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums31 lo wChunk bigs wantNeg ms
  | .node sh .empty r, wBig, bigs, wantNeg =>
    extAndCheckTreeV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums31 r (Nat.shiftRight wBig sh) (splitBigsHi sh bigs) wantNeg
  | .node sh l .empty, wBig, bigs, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let his := splitBigsHi sh bigs
    extAndCheckTreeV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums31 l wLo (splitBigsLo sh bigs his) wantNeg
  | .node sh l r, wBig, bigs, wantNeg =>
    let wHi := Nat.shiftRight wBig sh
    let wLo := Nat.sub wBig (Nat.shiftLeft wHi sh)
    let his := splitBigsHi sh bigs
    let los := splitBigsLo sh bigs his
    match extAndCheckTreeV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
            orderSums31 l wLo los wantNeg with
    | none => none
    | some wantMid =>
      extAndCheckTreeV4 kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums31 r wHi his wantMid

def shiftSums31 : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (sR, sI) :: rest => (Nat.shiftLeft sR 31, Nat.shiftLeft sI 31) :: shiftSums31 rest

def checkOSWindowWithCore (cert : OSWindowCert) (core : BluesteinCore) (pb : PackBundle) : Bool :=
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
        if !(Nat.ble (Nat.shiftLeft 1 77) halfDu96 && Nat.ble halfDu96 (Nat.shiftLeft 1 98)) then false
        else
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
            match extAndCheckTreeV4 (Nat.sub cert.K 1) cert.cIdx cert.ν tp h96 halfDu96 halfAlpha96
                    tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 (shiftSums31 sums) idxTree core.wConv bigs cert.initNeg with
            | some _ => true
            | none => false

def checkOSWindowFromPBV4 (cert : OSWindowCert) (pb : PackBundle) : Bool :=
  let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  match buildBluesteinCore alpha96 cert.K cert.M cert.cIdx with
  | none => false
  | some core => checkOSWindowWithCore cert core pb

end Buthe.StageTwo.Opt.OSV4
