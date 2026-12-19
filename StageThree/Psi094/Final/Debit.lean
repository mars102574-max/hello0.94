import Opt.Stage3BandlimitedWeighted
import Psi094.Weight.Freeze

/-! Upper bounds on the error of the Q20 boxes in the proof.
The much finer candidate search interval does not enter this estimate. -/
namespace Psi094.Final
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
set_option autoImplicit false
set_option maxHeartbeats 1500000

def slope (H : ℕ) (b : ZeroBox) : ℚ :=
  if 1 ≤ b.lower then
    44 * (2 / b.lower + 2 / (H:ℚ)) + (4 / b.lower^2 + 200 / (H:ℚ)^2)
  else 10 * 44 + 70

def tickScale : ℕ := 2^96

/-- Round each charge upwards before summing. Only integers cross a slice boundary. -/
def ticks (H : ℕ) (b : ZeroBox) : ℕ :=
  ⌈((b.multiplicity:ℚ) * (b.upper - b.lower) * slope H b) * tickScale⌉₊

def total (H : ℕ) (xs : List ZeroBox) : ℕ := (xs.map (ticks H)).sum

theorem total_append (H : ℕ) (xs ys : List ZeroBox) :
    total H (xs ++ ys) = total H xs + total H ys := by
  simp only [total, List.map_append, List.sum_append]

def debit (H n : ℕ) (xs : List ZeroBox) : ℚ :=
  (total H xs:ℚ) / tickScale + 2 * n * ((30 / (H:ℚ) + 7 / 1000000000) / H)

private theorem slope_cast (H : ℕ) (b : ZeroBox) :
    (slope H b:ℝ) = gvBoxLipWeight H 44 b := by
  have hc : (1:ℝ) ≤ b.lower ↔ (1:ℚ) ≤ b.lower := by norm_cast
  unfold slope gvBoxLipWeight
  by_cases h : (1:ℚ) ≤ b.lower
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (mt hc.mp h)]
    norm_num

private theorem box_cost (H : ℕ) (b : ZeroBox) :
    2 * ((b.multiplicity:ℝ) * boxHalfWidth b * gvBoxLipWeight H 44 b) ≤
      (ticks H b:ℝ) / tickScale := by
  have h : (b.multiplicity:ℚ) * (b.upper - b.lower) * slope H b * tickScale ≤
      (ticks H b:ℚ) := Nat.le_ceil _
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  rw [slope_cast] at hr
  apply (le_div_iff₀ (by norm_num [tickScale] : (0:ℝ) < tickScale)).mpr
  unfold boxHalfWidth
  convert hr using 1
  ring

theorem total_bound (H : ℕ) (xs : List ZeroBox) :
    gvMidErrConstWeighted H xs 44 ≤ (total H xs:ℝ) / tickScale := by
  induction xs with
  | nil => simp [gvMidErrConstWeighted, total]
  | cons b xs ih =>
    unfold gvMidErrConstWeighted total at ih ⊢
    rw [List.map_cons, List.sum_cons, mul_add, List.map_cons, List.sum_cons,
      Nat.cast_add, add_div]
    exact add_le_add (box_cost H b) ih

theorem debit_bound (H n : ℕ) (xs : List ZeroBox) :
    gvMidErrConstWeighted H xs 44 + 2 * n * Weight.rate H ≤ (debit H n xs:ℝ) := by
  unfold debit Weight.rate
  push_cast
  exact add_le_add (total_bound H xs) le_rfl

end Psi094.Final
