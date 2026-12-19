import Psi094.Rotate.Kernel

namespace Psi094.Rotate
open Buthe.StageTwo.Opt.OSKernel Psi094.Q40
set_option autoImplicit false
def checkOneGridSampleOSFFT (cert : OSWindowCert) (lc lr : Nat) (core : BluesteinCore)
    (bigs : List Nat) (sums : List (Nat × Nat)) (kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat)
    (m : Nat) (sVal : CN48) : Bool :=
  if !(Nat.blt m cert.M) then false
  else
    let slot := m + (cert.K - 1)
    let shBits := slot * KRON40_SLOT
    let wRaw := Nat.land (Nat.shiftRight core.wConv shBits) KRON40_MASK324
    let wRe := Nat.land wRaw KRON40_MASK108
    let wIm := Nat.shiftRight wRaw KRON40_SUB
    let dNeg := Nat.blt m cert.cIdx
    let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
    let δMag96 := Nat.mul h96 dAbs
    let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
    let rawC := extractCombineOrders40 shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 bigs sums
    check lc lr (Nat.add cert.t0Num (Nat.mul m cert.hNum)) cert.tShift cert.hNum
      cert.duNum cert.duShift halfAlpha96 m cert.cIdx rawC sVal rawErr48 epsGrid48

def checkGridStencilOSFFTAux (cert : OSWindowCert) (lc lr : Nat) (core : BluesteinCore)
    (bigs : List Nat) (sums : List (Nat × Nat)) (kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat) :
    Nat → List CN48 → Bool
  | _, [] => true
  | mCur, s :: ss =>
    checkOneGridSampleOSFFT cert lc lr core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 mCur s &&
    checkGridStencilOSFFTAux cert lc lr core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 (mCur + 1) ss

/-- Certify a batch of OS-FFT grid stencils `(mStart, sGrid)` against `centeredMainPoly cert.ν`,
    running `collectConvOrders40` ONCE across all stencils! -/
def checkGridStencilsOSFFT (cert : OSWindowCert) (core : BluesteinCore) (pb : PackBundle40)
    (lc lr : Nat) (epsGrid48 : Nat) (stencils : List (Nat × List CN48)) : Bool :=
  if !(Nat.ble 1 cert.R && Nat.ble cert.R 8 &&
       Nat.ble 1 cert.K && Nat.ble cert.K 65536 &&
       Nat.ble 1 cert.M && Nat.ble cert.M 65536 &&
       Nat.blt cert.cIdx cert.M &&
       Nat.ble 4 cert.ν && Nat.ble cert.ν 80000 &&
       Nat.ble cert.tShift 80 && Nat.ble cert.duShift 80 &&
       (core.K == cert.K) && (core.M == cert.M) && (core.cIdx == cert.cIdx)) then false
  else
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let tcInt := Nat.shiftRight tcNum cert.tShift
    let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
    let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
    let halfDu96 := Nat.shiftRight du96 1
    let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
    let halfAlpha96 := Nat.shiftRight alpha96 1
    let maxGap96 := Nat.shiftLeft cert.maxGap80 16
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144) 2
    let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
    if !(Nat.ble 100 tcInt && Nat.ble tcInt 40000000000 &&
         Nat.ble (Nat.shiftLeft 1 77) halfDu96 &&
         Nat.ble halfDu96 (Nat.shiftLeft 1 98) &&
         Nat.ble maxGap96 (Nat.add halfDu96 (Nat.shiftRight halfDu96 10)) &&
         Nat.ble maxZ48 (Nat.shiftRight Q48 1) &&
         Nat.ble maxGapZ48 Q48 &&
         Nat.ble alpha96 (Nat.shiftLeft 1 100)) then false
    else
      let hasPartial := !Nat.beq pb.slotInChunk 0
      let convProds := collectConvOrders40 cert.R cert.K core.pConv hasPartial pb
      let maxL1 := maxL1Aux40 convProds 0
      if !(Nat.ble maxL1 (Nat.shiftLeft 1000 40)) then false
      else
        let maxConvErr48 := maxConvErrAux40 convProds 84992
        let bigs := extractBigs40 convProds
        let sums := extractSums40 convProds
        let zPowHi := zPow48Hi maxGapZ48 cert.R Q48
        let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) (factNat cert.R)) 4
        let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
          (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
        let baseErr48 := Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48
        let rawErr48 := (baseErr48 + 1) / 2
        let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON40_BA) KRON40_BC
        stencils.all fun st =>
          checkGridStencilOSFFTAux cert lc lr core bigs sums kBaBc2 halfDu96 h96 halfAlpha96
            rawErr48 epsGrid48 st.1 st.2


end Psi094.Rotate
