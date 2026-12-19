import Psi094.EM.E1146.ClosedWindow
import Psi094.EM.E1210.ClosedWindow
import Psi094.EM.E1300.ClosedWindow
import Psi094.EM.E1390.ClosedWindow
import Psi094.EM.E1480.ClosedWindow
import Psi094.EM.E1570.ClosedWindow
import Psi094.EM.E1660.ClosedWindow
import Psi094.EM.E1750.ClosedWindow
import Psi094.EM.E1840.ClosedWindow
import Psi094.EM.E1930.ClosedWindow
import Psi094.EM.Combine
import Psi094.Midpoint.Total
import Psi094.Midpoint.Sweep

/-! The previous high-precision prefix, extended to 2000 with a second
independently bracketed segment and the already proved total count. -/
namespace Psi094.EM
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3BandlimitedWeighted Psi094.Midpoint
open Generated.Psi094.EM
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 65536

def additions := E1146.ClosedWindow.raw ++
    E1210.ClosedWindow.raw ++
    E1300.ClosedWindow.raw ++
    E1390.ClosedWindow.raw ++
    E1480.ClosedWindow.raw ++
    E1570.ClosedWindow.raw ++
    E1660.ClosedWindow.raw ++
    E1750.ClosedWindow.raw ++
    E1840.ClosedWindow.raw ++
    E1930.ClosedWindow.raw

def boxes749 := additions.map (wideBoxOfRat unit20)

def list2000 := first1146 ++ boxes749

theorem segment749 : Segment (2/1048576) 1146 2000 boxes749 := by
  have hh := make_segment (l:=1146) (u:=2000) (k:=2) (xs:=additions)
    (by decide) (by decide +kernel) (join (join (join (join (join (join (join (join (join E1146.ClosedWindow.gains E1210.ClosedWindow.gains) E1300.ClosedWindow.gains) E1390.ClosedWindow.gains) E1480.ClosedWindow.gains) E1570.ClosedWindow.gains) E1660.ClosedWindow.gains) E1750.ClosedWindow.gains) E1840.ClosedWindow.gains) E1930.ClosedWindow.gains)
    cnt749 (by decide +kernel)
  unfold boxes749
  simpa only [unit20,Nat.cast_ofNat,show (2^20:ℕ) = 1048576 by decide] using hh

theorem narrow2000 : ValidWideZeroList 0 2000 list2000 ∧
    ∀ b ∈ list2000, Fine (2/1048576) b :=
  complete (by norm_num) segment749

theorem prefix_length : list2000.length = 1517 := by decide +kernel

theorem prefix_error {T : ℝ} (ht : T ≤ 44) :
    gvMidErrConstWeighted 37500000000 list2000 T ≤ 7051469/10^9 := by
  have hv := narrow2000.1
  exact (numeric (by norm_num) ht (by norm_num) (by norm_num) hv narrow2000.2
    (Mass.through (by decide)) (density375 (by decide))).trans (by norm_num)

#print axioms segment749
#print axioms narrow2000
#print axioms prefix_length
#print axioms prefix_error
end Psi094.EM
