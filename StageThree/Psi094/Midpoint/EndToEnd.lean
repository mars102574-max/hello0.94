import Psi094.Midpoint.Total
import Psi094.Midpoint.Sweep
import Psi094.Midpoint.Pilot

/-! The two remaining inputs are a certified list of sufficiently narrow
boxes and a bound on the real-valued sweep over the entire range of x.
The existing 1146 prefix and the uppermost W4 pilot are usable as-is. -/
namespace Psi094.Midpoint
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Psi094.Tail Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem width4 {A : ℕ} {bs : List ZeroBox} {T : ℝ}
    (ha : A ≤ 37500000000) (ht : T ≤ 44)
    (hv : ValidWideZeroList 0 A bs) (hf : ∀ b ∈ bs, Fine (4/1048576) b) :
    gvMidErrConstWeighted 37500000000 bs T ≤ 14102936/10^9 :=
  (numeric (by norm_num) ht (by norm_num) (by norm_num) hv hf
    (Mass.through ha) (density375 ha)).trans (by norm_num)

theorem full375 {δ B : ℝ} (hd : 1/(2:ℝ)^64 ≤ δ) (hd1 : δ ≤ 1)
    (hb : B + (1/10^12 + 3697*δ) ≤ 939899946/10^9) :
    Enough 37500000000 37500000000 δ B :=
  reduce (R:=54/10^9) (by norm_num) (by norm_num) le_rfl
    (empty_charge _) Mass.upper (by simpa using density375 (A:=37500000000) le_rfl)
    (by simpa using bound375 (A:=37500000000) le_rfl) hd hd1 (by linarith)

theorem full375_W4 : Enough 37500000000 37500000000 (4/1048576) (925797/10^6) :=
  full375 (by norm_num) (by norm_num) (by norm_num)

theorem full375_W2 : Enough 37500000000 37500000000 (2/1048576) (932848/10^6) :=
  full375 (by norm_num) (by norm_num) (by norm_num)

theorem full375_W1 : Enough 37500000000 37500000000 (1/1048576) (936374/10^6) :=
  full375 (by norm_num) (by norm_num) (by norm_num)

theorem short365_W4 : Enough 37500000000 36500000000 (4/1048576) (915930/10^6) :=
  reduce (R:=52/10^9) (by norm_num) (by norm_num) (by decide)
    Top375.bounded_1000000000 (Mass.through (by decide))
    (by simpa using density375 (A:=36500000000) (by decide))
    (by simpa using bound365) (by norm_num) (by norm_num) (by norm_num)

theorem short341_W4 : Enough 35000000000 34100000000 (4/1048576) (916680/10^6) :=
  reduce (R:=54/10^9) (by norm_num) (by norm_num) (by decide)
    Top350.bounded_900000000 (Mass.through (by decide))
    (by simpa using density350 (A:=34100000000) (by decide))
    (by simpa using bound350 (A:=34100000000) (by decide))
    (by norm_num) (by norm_num) (by norm_num)

theorem pilot_to_decade {xs : List ZeroBox}
    (h : Segment (4/1048576) 1146 37499999952 xs)
    (hb : OnDecade 37500000000 (first1146++(xs++Psi094.Stage2.Narrow.boxes)) (925797/10^6)) :
    Buthe.PsiBoundOn (10^18) (10^19) :=
  full375_W4 (with_last48 h) hb

#print axioms width4
#print axioms full375_W4
#print axioms full375_W2
#print axioms full375_W1
#print axioms short365_W4
#print axioms short341_W4
#print axioms pilot_to_decade
end
end Psi094.Midpoint
