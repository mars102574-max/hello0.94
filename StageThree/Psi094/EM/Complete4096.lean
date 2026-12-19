import Psi094.EM.Seal
import Psi094.EM.Limit
import Psi094.EM.E2000.ClosedWindow
import Psi094.EM.E2092.ClosedWindow
import Psi094.EM.E2184.ClosedWindow
import Psi094.EM.E2276.ClosedWindow
import Psi094.EM.E2368.ClosedWindow
import Psi094.EM.E2460.ClosedWindow
import Psi094.EM.E2552.ClosedWindow
import Psi094.EM.E2644.ClosedWindow
import Psi094.EM.E2736.ClosedWindow
import Psi094.EM.E2828.ClosedWindow
import Psi094.EM.E2920.ClosedWindow
import Psi094.EM.E3012.ClosedWindow
import Psi094.EM.E3104.ClosedWindow
import Psi094.EM.E3196.ClosedWindow
import Psi094.EM.E3288.ClosedWindow
import Psi094.EM.E3380.ClosedWindow
import Psi094.EM.E3472.ClosedWindow
import Psi094.EM.E3564.ClosedWindow
import Psi094.EM.E3656.ClosedWindow
import Psi094.EM.E3748.ClosedWindow
import Psi094.EM.E3840.ClosedWindow
import Psi094.EM.E3932.ClosedWindow
import Psi094.EM.E4024.ClosedWindow

namespace Psi094.EM
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3BandlimitedWeighted Psi094.Midpoint
open Generated.Psi094.EM
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 131072

def rows4096 := ((((E2000.ClosedWindow.raw ++ E2092.ClosedWindow.raw) ++ (E2184.ClosedWindow.raw ++ (E2276.ClosedWindow.raw ++ E2368.ClosedWindow.raw))) ++ ((E2460.ClosedWindow.raw ++ (E2552.ClosedWindow.raw ++ E2644.ClosedWindow.raw)) ++ (E2736.ClosedWindow.raw ++ (E2828.ClosedWindow.raw ++ E2920.ClosedWindow.raw)))) ++ (((E3012.ClosedWindow.raw ++ (E3104.ClosedWindow.raw ++ E3196.ClosedWindow.raw)) ++ (E3288.ClosedWindow.raw ++ (E3380.ClosedWindow.raw ++ E3472.ClosedWindow.raw))) ++ ((E3564.ClosedWindow.raw ++ (E3656.ClosedWindow.raw ++ E3748.ClosedWindow.raw)) ++ (E3840.ClosedWindow.raw ++ (E3932.ClosedWindow.raw ++ E4024.ClosedWindow.raw)))))
def boxes2056 := rows4096.map (wideBoxOfRat unit20)
def list4096 := list2000 ++ boxes2056

theorem all_gains : ∀ p ∈ rows4096, HasRoot p := (join (join (join (join E2000.ClosedWindow.gains E2092.ClosedWindow.gains) (join E2184.ClosedWindow.gains (join E2276.ClosedWindow.gains E2368.ClosedWindow.gains))) (join (join E2460.ClosedWindow.gains (join E2552.ClosedWindow.gains E2644.ClosedWindow.gains)) (join E2736.ClosedWindow.gains (join E2828.ClosedWindow.gains E2920.ClosedWindow.gains)))) (join (join (join E3012.ClosedWindow.gains (join E3104.ClosedWindow.gains E3196.ClosedWindow.gains)) (join E3288.ClosedWindow.gains (join E3380.ClosedWindow.gains E3472.ClosedWindow.gains))) (join (join E3564.ClosedWindow.gains (join E3656.ClosedWindow.gains E3748.ClosedWindow.gains)) (join E3840.ClosedWindow.gains (join E3932.ClosedWindow.gains E4024.ClosedWindow.gains)))))

theorem certified : Segment (2/1048576) 2000 4096 boxes2056 ∧
    ZetaWindow.count ((2000:ℕ):ℝ) ((4096:ℕ):ℝ) = 2056 := by
  have hh := sealSegment (l:=2000) (u:=4096) (k:=2) (xs:=rows4096)
    (by decide) (by decide +kernel) all_gains upper4096 (by decide +kernel)
  unfold boxes2056
  simpa only [unit20,Nat.cast_ofNat,show (2^20:ℕ) = 1048576 by decide] using hh

theorem segment2056 : Segment (2/1048576) 2000 4096 boxes2056 := certified.1

theorem narrow4096 : ValidWideZeroList 0 4096 list4096 ∧
    ∀ b ∈ list4096, Fine (2/1048576) b := join2000 segment2056

theorem length4096 : list4096.length = 3573 := by decide +kernel

theorem exact4096 : ZetaWindow.count 0 4096 = 3573 := by
  have hp : ZetaWindow.count 0 2000 = 1517 :=
    Buthe.Opt.MidRange1e8.Stage2PrefixEndToEnd.glued_0_2000_validWideZeroList.2
  have hs : ZetaWindow.count 2000 4096 = 2056 := by simpa only [Nat.cast_ofNat] using certified.2
  rw [← ZetaWindow.count_append (by norm_num : (0:ℝ) ≤ 2000)
      (by norm_num : (2000:ℝ) ≤ 4096),hp,hs]

#print axioms narrow4096
#print axioms length4096
#print axioms exact4096
end Psi094.EM
