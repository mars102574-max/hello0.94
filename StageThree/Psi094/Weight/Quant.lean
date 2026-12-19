import Psi094.Weight.Poly
import Psi094.Weight.Moments
import Opt.OSFFTBridgeTrig

/-! The 15 coefficients are fixed integers with a common scale 2^80.
Only these constants, the midpoint and H enter the smooth weight. -/
namespace Psi094.Weight
open Finset Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

def c (k : ℕ) : ℝ := (dyad k:ℝ) / unit80
def fixed (z : ℂ) : ℂ :=
  2/3 + ∑ k ∈ range 15, z^(k+1) * (c k:ℂ)

lemma scale_pos : (0:ℝ) < unit80 := by norm_num [unit80]

lemma denomI_cast (n : ℕ) : (denomI n:ℝ) = 4*((n:ℝ)+2)^2-1 := by
  change ((4*(n+2)^2-1:ℕ):ℝ) = _
  rw [Nat.cast_sub (show 1 ≤ 4*(n+2)^2 from Nat.succ_le_of_lt (by positivity))]
  push_cast
  rfl

lemma piece_error (n k : ℕ) :
    |(q n)^(k+2)*(unit80:ℝ) - (pieceI n k:ℝ)| ≤ 1 := by
  have hd : 0 < denomI n := by
    rw [← Nat.cast_pos (α:=ℝ),denomI_cast];nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht := nat_div_real_bounds (unit80*4^(k+2)) ((denomI n)^(k+2)) (by positivity)
  have hx : ((unit80*4^(k+2):ℕ):ℝ) / (((denomI n)^(k+2):ℕ):ℝ) =
      (q n)^(k+2)*(unit80:ℝ) := by
    rw [q,div_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,denomI_cast]
    ring
  rw [hx] at ht
  change |(q n)^(k+2)*(unit80:ℝ) - ((unit80*4^(k+2)/(denomI n)^(k+2):ℕ):ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

lemma moment_error (N k : ℕ) :
    |moment N k * (unit80:ℝ) - (momentI N k:ℝ)| ≤ N := by
  have h := List.sum_toFinset (fun n => pieceI n k) (List.nodup_range (n:=N))
  rw [List.toFinset_range] at h
  rw [momentI,← h,Nat.cast_sum,moment,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun n (_:n ∈ range N) => piece_error n k)).trans (by simp)

theorem c_error {k : ℕ} (hk : k ∈ range 15) :
    |moment 1024 k - c k| ≤ 1024 / (unit80:ℝ) := by
  have h : dyad k = momentI 1024 k := dyad_eq ⟨k,mem_range.mp hk⟩
  rw [c,h,← mul_div_cancel_right₀ (moment 1024 k) scale_pos.ne',← sub_div,
      abs_div,abs_of_pos scale_pos]
  exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_ofNat] using moment_error 1024 k) scale_pos.le

theorem fixed_error {z : ℂ} (hz : ‖z‖ ≤ 4/5) :
    ‖series z - fixed z‖ ≤ 3/1000000000 := by
  have hh : ‖poly 1024 15 z - fixed z‖ ≤ 15*(1024/(unit80:ℝ)) := by
    rw [poly,fixed,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b:=∑ _k ∈ range 15, 1024/(unit80:ℝ)) (Finset.sum_le_sum fun k hk => ?_) (by simp)
    rw [← mul_sub,norm_mul,norm_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (hz.trans (by norm_num))) (c_error hk)
      (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have h := (norm_add_le _ _).trans (add_le_add (uniform_error hz) hh)
  rw [sub_add_sub_cancel] at h
  exact h.trans (by norm_num [unit80])

#print axioms fixed_error
end
end Psi094.Weight
