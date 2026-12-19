import Psi094.Stage2.H375Q.Phase3Base
import Psi094.Q40.Grid
import Psi094.Interp.Cache

namespace Generated.Psi094.Stage2.H375N.SincTuring
open Buthe.StageTwo.Opt
open _root_.Psi094.Q40 Buthe.StageTwo.FastStage2 Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSBridge Buthe.Opt.OSFFTSincNarrow
open Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage2ClosedWindowDemo Buthe.Opt.Stage2TopWindowGlue
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd
open Generated.Psi094.Stage2.H375Q Generated.Psi094.Stage2.H375Q.Core Generated.Psi094.Stage2.H375Q.Phase3
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def anchorU0 : Nat := 354577405862133891072
def anchor128 : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0,
    invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 54).add (log3F.smul 9) }

def logNuDelta : F128 := (log1p128 32 48 (F128.ofRat true 739 39366)).getD F128.zero
def logNu128 : F128 := ((log2F.smul 2).add (log3F.smul 9)).add logNuDelta
theorem logNuDelta_ok : log1p128 32 48 (F128.ofRat true 739 39366) = some logNuDelta := by decide +kernel

def epsGrid48 : Nat := 163587114
def den : Nat := 1048576

open Psi094.Stage2.Wide

def winAnchor : SincWindowAnchor where
  ν := 77254
  t0Num := 39321599932891136
  hNum := 49152
  tShift := 20
  den := 1048576
  pLoWin := 39321599933939712
  pHiWin := 39321600015728640
  epsGrid48 := 163587114
  tNegQuarter48 := 1012690980807
  tNegQuarterErr48 := 1264
  errRS0_48 := 17044042
  phi0T96 := 32484797004961793282858604205
  phi1T96 := 70959479921341815006867476605
  phi2T128 := 361050805556414746824450866
  phiErr48 := 121876
  p0_96 := 66578573792951090222486472459
  p1_96 := 81610120743115270682325
  p2_128 := 2336752001354352060534
  lipSlope48 := 839894116778
theorem winAnchor_ok : checkSincWindowAnchor anchor128 logNu128 winAnchor = true := by decide +kernel


end Generated.Psi094.Stage2.H375N.SincTuring
