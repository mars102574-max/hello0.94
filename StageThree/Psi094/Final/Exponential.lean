import Psi094.Final.Ball
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Rational bounds for logarithmic endpoints and the static exponential.
Start with 1+z ≤ exp z ≤ 1/(1-z) and round outward after each square. -/
namespace Psi094.Final.Eval
set_option autoImplicit false
set_option maxHeartbeats 1200000

def power (z : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1+z, (1-z)⁻¹)
  | n+1 =>
    let p := power z n
    (max 0 (down (p.1^2)), up (p.2^2))

private theorem power_bounds {z : ℚ} (hl : 0 ≤ z) (hu : z < 1) (n : ℕ) :
    0 ≤ ((power z n).1:ℝ) ∧
    ((power z n).1:ℝ) ≤ Real.exp (2^n * (z:ℝ)) ∧
    Real.exp (2^n * (z:ℝ)) ≤ ((power z n).2:ℝ) := by
  induction n with
  | zero =>
    have hl' : (0:ℝ) ≤ z := by exact_mod_cast hl
    have hu' : (z:ℝ) < 1 := by exact_mod_cast hu
    simp only [power, pow_zero, one_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_inv]
    refine ⟨by linarith, by linarith [Real.add_one_le_exp z], ?_⟩
    apply (le_inv_comm₀ (Real.exp_pos _) (sub_pos.mpr hu')).mpr
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(z:ℝ))]
  | succ n ih =>
    obtain ⟨hn, h₁, h₂⟩ := ih
    have a := (Rat.cast_le (K:=ℝ)).mpr (down_le ((power z n).1^2))
    have b := (Rat.cast_le (K:=ℝ)).mpr (le_up ((power z n).2^2))
    rw [Rat.cast_pow] at a b
    have he : Real.exp (2^(n+1) * (z:ℝ)) = Real.exp (2^n * (z:ℝ)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simp only [power, Rat.cast_max, Rat.cast_zero, he]
    exact ⟨le_max_left _ _, max_le (sq_nonneg _)
      (a.trans (pow_le_pow_left₀ hn h₁ 2)),
      (pow_le_pow_left₀ (Real.exp_pos _).le h₂ 2).trans b⟩

def exponential (x : ℚ) := power (x / 2^96) 96

theorem exp_bounds {x : ℚ} (hl : 0 ≤ x) (hu : x < 2^96) :
    ((exponential x).1:ℝ) ≤ Real.exp x ∧ Real.exp x ≤ ((exponential x).2:ℝ) := by
  have hz : x / 2^96 < 1 := (div_lt_one (by norm_num)).mpr hu
  have h := (power_bounds (by positivity) hz 96).2
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ)^96 ≠ 0)] at h
  exact h

end Psi094.Final.Eval
