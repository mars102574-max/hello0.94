import Psi094.Weight.Series

/-! A polynomial of fixed degree approximating the regular part of the
cotangent expansion. Its coefficients depend only on N. The leading
moment 2/3 is exact even though later moments use only N summands. -/
namespace Psi094.Weight
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def moment (N k : ℕ) : ℝ := ∑ n ∈ range N, (q n)^(k+2)
def poly (N L : ℕ) (z : ℂ) : ℂ :=
  2/3 + ∑ k ∈ range L, z^(k+1) * (moment N k:ℂ)

lemma first {z : ℂ} (hz : ‖z‖ ≤ 4/5) (n : ℕ) :
    term z n - (q n:ℂ) = z * (q n:ℂ) * term z n := by
  have h : 1-z*(q n:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom hz n))
  have h1 : (1-z*(q n:ℂ))*term z n = q n := by rw [term,mul_div_cancel₀ _ h]
  linear_combination h1

lemma remainder {z : ℂ} (hz : ‖z‖ ≤ 4/5) (n L : ℕ) :
    term z n - (q n:ℂ) -
      ∑ k ∈ range L, z^(k+1)*(q n:ℂ)^(k+2) =
    (z*(q n:ℂ))^(L+1)*term z n := by
  induction L with
  | zero => simpa using first hz n
  | succ L ih =>
    rw [sum_range_succ,← sub_sub,ih]
    calc
      _ = (z*(q n:ℂ))^(L+1)*(term z n-(q n:ℂ)) := by rw [mul_pow,pow_succ _ (L+1)];ring
      _ = _ := by rw [first hz n,pow_succ _ (L+1)];ring

lemma finite_error {z : ℂ} (hz : ‖z‖ ≤ 4/5) (N L : ℕ) :
    ‖(∑ n ∈ range N, (term z n - (q n:ℂ))) -
       ∑ k ∈ range L, z^(k+1)*(moment N k:ℂ)‖ ≤ (1/4:ℝ)^(L+1)*(4/3) := by
  simp only [moment,Complex.ofReal_sum,Complex.ofReal_pow,Finset.mul_sum]
  rw [Finset.sum_comm (s:=range L),← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ n ∈ range N, 2*q n ≤ 4/3 := by
    rw [← Finset.mul_sum, q_sum]
    have ht : 0 ≤ tailBound N := by unfold tailBound;positivity
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ (1/4)^(L+1)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [remainder hz, norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ratio hz n) _) (term_le hz n)
    (norm_nonneg _) (by positivity)

lemma tail_error {z : ℂ} (hz : ‖z‖ ≤ 4/5) (N : ℕ) :
    ‖(series z-2/3) - ∑ n ∈ range N, (term z n - (q n:ℂ))‖ ≤ 2*q N*tailBound N := by
  have hq : HasSum (fun n => (q n:ℂ)) (2/3:ℂ) := by
    simpa using Complex.hasSum_ofReal.mpr q_hasSum
  have hs := (hasSum_nat_add_iff' N).mpr ((series_sum hz).sub hq)
  refine hs.norm_le_of_bounded ((q_tail N).mul_left (2*q N)) (fun n => ?_)
  rw [first hz,norm_mul,norm_mul,q_norm]
  have h1 := q_decr (show N ≤ n+N by omega)
  calc
    _ ≤ 1 * q N * (2*q (n+N)) := mul_le_mul
      (mul_le_mul (hz.trans (by norm_num)) h1 (q_pos _).le zero_le_one) (term_le hz _)
      (norm_nonneg _) (by have := q_pos N; positivity)
    _ = _ := by ring

theorem poly_error {z : ℂ} (hz : ‖z‖ ≤ 4/5) (N L : ℕ) :
    ‖series z - poly N L z‖ ≤ 2*q N*tailBound N + (1/4:ℝ)^(L+1)*(4/3) := by
  rw [poly,← sub_sub]
  have h := (norm_add_le _ _).trans (add_le_add (tail_error hz N) (finite_error hz N L))
  rwa [sub_add_sub_cancel] at h

theorem uniform_error {z : ℂ} (hz : ‖z‖ ≤ 4/5) :
    ‖series z - poly 1024 15 z‖ ≤ 1/400000000 := by
  exact (poly_error hz _ _).trans (by norm_num [q,tailBound])

#print axioms uniform_error
end
end Psi094.Weight
