import Psi094.Interp.Slope
import Opt.OSFFTSincNarrow

/-! Transfer bounds for a weighted sum of frequencies. Both cancellation
    and the individual errors of approximate samples are retained. -/
namespace Psi094.Interp
open Complex Finset Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def weighted (n : ℕ) (c : ℕ → ℝ) (f : ℕ → ℂ) :=
  ∑ j ∈ range (n+1), (c j:ℂ) * f j

theorem perturbed {n : ℕ} {c : ℕ → ℝ} {f g : ℕ → ℂ} {e : ℝ}
    (h : ∀ j ∈ range (n+1), ‖f j - g j‖ ≤ e) :
    ‖weighted n c f - weighted n c g‖ ≤
        (∑ j ∈ range (n+1), |c j|) * e := by
  rw [weighted,weighted,← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

def signal {ι : Type*} (s : Finset ι) (A : ι → ℂ) (Ω : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ s, A i * expI (Ω i * t)

theorem signal_error {ι : Type*} {s : Finset ι} {A : ι → ℂ} {Ω : ι → ℝ}
    {n : ℕ} {a h P L : ℝ} {c : ℕ → ℝ} (hw : Weights n a h P c)
    (hΩ : ∀ i ∈ s, |Ω i| ≤ L) (t : ℝ) :
    ‖weighted n c (fun j => signal s A Ω (t+offset a h j)) - signal s A Ω t‖ ≤
      (∑ i ∈ s, ‖A i‖) * (|P| * (|h| * L)^n * L) := by
  have hu : weighted n c (fun j => signal s A Ω (t+offset a h j)) =
      ∑ i ∈ s, A i * expI (Ω i * t) * transfer n a h c (Ω i) := by
    simp only [weighted,signal,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transfer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, expI_add, mul_comm (Ω i) (offset _ _ _)]
    ring
  rw [hu, signal, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← mul_sub_one, norm_mul, norm_mul, norm_expI, mul_one]
  exact mul_le_mul_of_nonneg_left (transfer_error hw (hΩ i hi)) (norm_nonneg _)

lemma log_limit {ν : ℕ} (hν : 1 ≤ ν) (hu : ν ≤ 80000) :
    Real.log (ν : ℝ) ≤ 12 := by
  refine (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < ν from hν))).mpr ?_
  have h : (27:ℝ)/10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) h.le 12
  have h2 : Real.exp (12:ℝ) = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]; norm_num
  exact le_trans (show (ν:ℝ) ≤ 80000 by exact_mod_cast hu)
    (by rw [h2]; exact le_trans (by norm_num) h1)

theorem centered_error {ν n : ℕ} {a h P : ℝ} {c : ℕ → ℝ}
    (hν : 1 ≤ ν) (hu : ν ≤ 80000) (hw : Weights n a h P c) (t : ℝ) :
    ‖weighted n c (fun j => centeredMainPoly ν (t+offset a h j)) - centeredMainPoly ν t‖ ≤
      570 * (|P| * (|h| * 6)^n * 6) := by
  let A := fun m : ℕ => ((1 / Real.sqrt (m:ℝ) : ℝ):ℂ)
  let Ω := fun m : ℕ => Real.log (ν:ℝ) / 2 - Real.log (m:ℝ)
  have hs (x : ℝ) : centeredMainPoly ν x = signal (Icc 1 ν) A Ω x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [expI,A,Ω,Complex.ofReal_mul,mul_assoc]
  have hh : ∀ i ∈ Icc 1 ν, |Ω i| ≤ 6 := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    have h0 := Real.log_nonneg (show (1:ℝ) ≤ i by exact_mod_cast h₁)
    have hle := Real.log_le_log (show (0:ℝ) < i by exact_mod_cast (show 0 < i from h₁))
      (show (i:ℝ) ≤ ν by exact_mod_cast h₂)
    unfold Ω
    exact abs_le.mpr ⟨by linarith [log_limit hν hu], by linarith [log_limit hν hu]⟩
  have ha : (∑ i ∈ Icc 1 ν, ‖A i‖) ≤ 570 := by
    have hs' (i : ℕ) : ‖A i‖ = 1 / Real.sqrt (i:ℝ) := by
      simp only [A, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (i:ℝ))]
    simp_rw [hs']
    refine (sum_inv_sqrt_le_two_sqrt ν).trans ?_
    have hr := Real.sqrt_le_sqrt (show (ν:ℝ) ≤ 285^2 by
      refine le_trans (show (ν:ℝ) ≤ 80000 by exact_mod_cast hu) (by norm_num))
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 285)] at hr
    linarith
  simp_rw [hs]
  exact (signal_error (A:=A) hw hh t).trans (mul_le_mul_of_nonneg_right ha (by positivity))

#print axioms centered_error
end
end Psi094.Interp
