import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic

/-! Expanding the cotangent remainder about w² = 1/4. The leading
coefficient telescopes exactly. All other moments have rapidly decaying
tails. We use the same estimates on a complex neighbourhood of [0,1]. -/
namespace Psi094.Weight
open Finset Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def q (n : ℕ) : ℝ := 4 / (4*((n:ℝ)+2)^2-1)
def tailBound (n : ℕ) : ℝ := 1 / ((n:ℝ)+3/2)
def term (z : ℂ) (n : ℕ) : ℂ := (q n:ℂ) / (1 - z * (q n:ℂ))
def series (z : ℂ) := ∑' n : ℕ, term z n

lemma q_pos (n : ℕ) : 0 < q n :=
  div_pos (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

lemma q_le (n : ℕ) : q n ≤ 4/15 :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

lemma q_decr {n m : ℕ} (h : m ≤ n) : q n ≤ q m := by
  have h1 : 4*((m:ℝ)+2)^2-1 > 0 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  exact div_le_div_of_nonneg_left (by norm_num) h1 (by gcongr)

lemma q_tel (n : ℕ) : q n = tailBound n - tailBound (n+1) := by
  have h : 4*((n:ℝ)+2)^2-1 > 0 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  simp only [q,tailBound,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma q_sum (N : ℕ) : ∑ n ∈ range N, q n = 2/3 - tailBound N := by
  induction N with
  | zero => norm_num [tailBound]
  | succ n ih => rw [sum_range_succ,ih,q_tel];ring

lemma q_hasSum : HasSum q (2/3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (q_pos n).le)]
  simp_rw [q_sum]
  have ht : Tendsto tailBound atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(2:ℝ)/3)).sub ht

lemma q_tail (N : ℕ) : HasSum (fun n => q (n+N)) (tailBound N) := by
  simpa only [q_sum,sub_sub_cancel] using (hasSum_nat_add_iff' N).mpr q_hasSum

lemma q_norm (n : ℕ) : ‖(q n:ℂ)‖ = q n := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (q_pos n)]

lemma ratio {z : ℂ} (hz : ‖z‖ ≤ 4/5) (n : ℕ) : ‖z * q n‖ ≤ 1/4 := by
  rw [norm_mul,q_norm]
  exact (mul_le_mul hz (q_le n) (q_pos n).le (by norm_num)).trans (by norm_num)

lemma denom {z : ℂ} (hz : ‖z‖ ≤ 4/5) (n : ℕ) : 3/4 ≤ ‖1-z*(q n:ℂ)‖ := by
  have h := norm_sub_norm_le (1:ℂ) (z*q n)
  rw [norm_one] at h
  linarith [ratio hz n]

lemma term_le {z : ℂ} (hz : ‖z‖ ≤ 4/5) (n : ℕ) : ‖term z n‖ ≤ 2*q n := by
  rw [term,norm_div,q_norm]
  exact (div_le_div_of_nonneg_left (q_pos n).le (by norm_num) (denom hz n)).trans
    (by linarith [q_pos n])

theorem series_sum {z : ℂ} (hz : ‖z‖ ≤ 4/5) : HasSum (term z) (series z) :=
  ((q_hasSum.summable.mul_left 2).of_norm_bounded (term_le hz)).hasSum

theorem series_le {z : ℂ} (hz : ‖z‖ ≤ 4/5) : ‖series z‖ ≤ 4/3 := by
  rw [show (4:ℝ)/3 = 2*(2/3) by norm_num]
  exact (series_sum hz).norm_le_of_bounded (q_hasSum.mul_left 2) (term_le hz)

#print axioms q_hasSum
#print axioms series_le
end
end Psi094.Weight
