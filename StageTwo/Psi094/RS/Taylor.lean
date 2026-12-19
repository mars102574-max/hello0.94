import Psi094.RS.Sinc

/-! Rational coefficients for the Taylor expansions of all four
functions. The same remainder bound works for every derivative. -/
namespace Psi094.RS
open Set Real Finset
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def sign (n : ℕ) : ℚ := if n%4=0 then 1 else if n%4=2 then -1 else 0
def coeff (n k : ℕ) : ℚ := sign (n+k) / ((n+k+1:ℕ)* (Nat.factorial k:ℚ))
def series (n m : ℕ) (x : ℝ) := ∑ k ∈ range m, (coeff n k:ℝ)*x^k

theorem sign_cast (n : ℕ) : (sign n:ℝ) = cos (n*(π/2)) := by
  have e : ∀ j : ℕ, j < 4 → (sign j:ℝ) = cos (j*(π/2)) := by
    intro j hj
    interval_cases j <;> norm_num [sign,show (2:ℝ)*(π/2)=π by ring,
      show (3:ℝ)*(π/2)=π/2+π by ring,Real.cos_add_pi]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 4
    · exact e n h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have ht : sign (4+m) = sign m := by unfold sign;rw [Nat.add_comm,Nat.add_mod_right]
    rw [ht,ih m (by omega),Nat.cast_add,Nat.cast_ofNat,
      show (4+(m:ℝ))*(π/2) = m*(π/2) + 2*π by ring,Real.cos_add_two_pi]

theorem S_lip (n : ℕ) (x y : ℝ) : |S n x - S n y| ≤ |x-y| := by
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=S n) (f':=S (n+1)) (C:=1)
      (fun a _ => (S_diff n a).hasDerivWithinAt)
      (fun a _ => by rw [Real.norm_eq_abs];exact S_abs _ _)
      (mem_univ y) (mem_univ x)

theorem S_iter (n k : ℕ) : iteratedDeriv k (S n) = S (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (S_diff (n+k) x).deriv

theorem S_smooth (n : ℕ) : ContDiff ℝ ∞ (S n) := by
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro k _
    rw [S_iter]
    exact continuous_iff_continuousAt.mpr fun x => (S_diff _ x).continuousAt
  · intro k _
    rw [S_iter]
    exact fun x => (S_diff _ x).differentiableAt

theorem eval_series (n m : ℕ) {x : ℝ} (h : 0 ≠ x) :
    taylorWithinEval (S n) m (uIcc 0 x) 0 x = series n (m+1) x := by
  rw [taylor_within_apply,series]
  apply Finset.sum_congr rfl
  intro k _
  have hc : ContDiff ℝ k (S n) := (S_smooth n).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) hc.contDiffAt left_mem_uIcc,
    S_iter,S_zero,smul_eq_mul,coeff,Rat.cast_div,sign_cast,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_natCast,sub_zero]
  simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
  ring

theorem series_bound (n m : ℕ) (x : ℝ) :
    |S n x - series n (m+1) x| ≤ |x|^(m+1)/(Nat.factorial (m+1):ℝ) := by
  by_cases h : (0:ℝ) = x
  · subst x
    simp only [series,Finset.sum_range_succ',zero_pow (Nat.succ_ne_zero _),
      mul_zero,Finset.sum_const_zero,zero_add,pow_zero,mul_one]
    simp [coeff,sign_cast,S_zero]
  rw [← eval_series n m h]
  have hc : ContDiff ℝ ((m+1:ℕ):ℕ∞) (S n) := (S_smooth n).of_le (by exact_mod_cast le_top)
  obtain ⟨y,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=m) h
    (show ContDiffOn ℝ ((m:ℕ∞)+1) (S n) (uIcc 0 x) by
      simpa using (hc.contDiffOn (s:=uIcc 0 x)))
  rw [he,S_iter,sub_zero,abs_div,abs_mul,abs_pow]
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.factorial (m+1)))]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (S_abs _ y) (by positivity)).trans_eq (one_mul _))
    (Nat.cast_nonneg _)

theorem series_close (n : ℕ) {x : ℝ} (h : |x| ≤ 2) :
    |S n x - series n 26 x| ≤ 1/10^18 := by
  refine (series_bound n 25 x).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _)
    (Nat.cast_nonneg _)).trans ?_
  norm_num [Nat.factorial]

#print axioms S_lip
#print axioms series_close
end
end Psi094.RS
