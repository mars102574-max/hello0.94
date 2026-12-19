import Psi094.Weight.Series

/-! Lipschitz bound on the entire disk used to move from the critical
line to real coefficients. No differentiation under a sum is needed. -/
namespace Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

lemma term_sub {z t : ℂ} (hz : ‖z‖ ≤ 4/5) (ht : ‖t‖ ≤ 4/5) (n : ℕ) :
    term z n - term t n = (z-t)*term z n*term t n := by
  have a : 1-z*(q n:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom hz n))
  have b : 1-t*(q n:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom ht n))
  have p (s : ℂ) (h : 1-s*(q n:ℂ) ≠ 0) : (1-s*(q n:ℂ))*term s n = q n :=
    mul_div_cancel₀ _ h
  linear_combination (1+t*term t n) * (p z a) - (1+z*term z n) * (p t b)

lemma term_dist {z t : ℂ} (hz : ‖z‖ ≤ 4/5) (ht : ‖t‖ ≤ 4/5) (n : ℕ) :
    ‖term z n - term t n‖ ≤ 2*‖z-t‖*q n := by
  rw [term_sub hz ht,mul_assoc,norm_mul,norm_mul]
  have h : ‖term z n‖ * ‖term t n‖ ≤ 2 * q n := by
    have hq := q_pos n
    exact (mul_le_mul ((term_le hz n).trans (show 2*q n ≤ 1 by linarith [q_le n]))
      (term_le ht n) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by ring_nf;exact le_rfl)

theorem series_dist {z t : ℂ} (hz : ‖z‖ ≤ 4/5) (ht : ‖t‖ ≤ 4/5) :
    ‖series z - series t‖ ≤ 2*‖z-t‖ := by
  have h := ((series_sum hz).sub (series_sum ht)).norm_le_of_bounded
    (q_hasSum.mul_left (2*‖z-t‖)) (term_dist hz ht)
  exact h.trans (by linarith [norm_nonneg (z-t)])

#print axioms series_dist
end
end Psi094.Weight
