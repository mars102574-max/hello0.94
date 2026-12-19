import Native.RiemannSiegel
import Zeta.RiemannSiegel.FirstOrder
import Direct300.Schedule
import Direct300.Fine

namespace Direct300.Kernel
open Native Enclosure
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev unit : ℕ := Direct300.unitD

-- Native.dyadic W = 2^(floor(log₂ (2 W)) + 1).
def W : ℕ := 2^(bits-2)
def tab512 := termTable 64 W
theorem grid_precision : tab512.Q = 2^512 := by decide +kernel

def strict (e b : Encl) : Bool :=
  decide ((b.cn:ℚ)/b.cd + (b.rn:ℚ)/b.rd + (e.rn:ℚ)/e.rd < (e.cn:ℚ)/e.cd)

theorem strict_sound {z a r : ℝ} {e b : Encl}
    (ha : e.Encloses a) (hr : b.Encloses r) (he : |z-a| ≤ r)
    (ok : strict e b = true) : if e.neg then z < 0 else 0 < z := by
  unfold strict at ok
  have m := (Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true ok)
  push_cast at m
  change |a - sfrac e.neg e.cn e.cd| ≤ (e.rn:ℝ)/e.rd at ha
  change |r - sfrac b.neg b.cn b.cd| ≤ (b.rn:ℝ)/b.rd at hr
  have c : sfrac b.neg b.cn b.cd ≤ (b.cn:ℝ)/b.cd := by
    cases h : b.neg
    · simp [sfrac]
    · simp only [sfrac,ite_true,neg_one_mul]
      exact neg_le_self (by positivity)
  have ub : r ≤ (b.cn:ℝ)/b.cd + (b.rn:ℝ)/b.rd := by linarith only [c,(abs_le.mp hr).2]
  cases h : e.neg
  · rw [h,sfrac_false_div] at ha
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [m,ub,(abs_le.mp he).1,(abs_le.mp ha).1]
  · rw [h] at ha
    simp only [sfrac,ite_true,neg_one_mul] at ha
    simp only [ite_true]
    linarith only [m,ub,(abs_le.mp he).2,(abs_le.mp ha).2]

def rs (x : ℕ) : Option Bool :=
  if x < 128*unit then none else
    (approx₁ tab512 x unit W).bind fun e =>
    (errBound₁ x unit W).bind fun r =>
    if strict e r then some e.neg else none

theorem rs_sound {x : ℕ} {b : Bool} (ok : rs x = some b) : Fine.signed (x,b) := by
  unfold rs at ok
  split at ok
  · cases ok
  rename_i hlo
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨e,he,r,hr,h⟩ := ok
  split at h
  · rename_i hc
    cases h
    have hp : (128:ℝ) ≤ sfrac false x unit := by
      rw [sfrac_false_div]
      exact (le_div_iff₀ (by norm_num [unit] : (0:ℝ) < unit)).mpr
        (by exact_mod_cast (le_of_not_gt hlo))
    have ht : 16 ≤ sfrac false x unit / (2*Real.pi) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_lt_four])
    have v := strict_sound (approx₁_encloses (termTable_valid 64 W) he)
      (errBound₁_encloses hr) (abs_hardyZRemainderRS_le ht) hc
    rw [sfrac_false_div] at v
    exact v
  · cases h

end Direct300.Kernel
