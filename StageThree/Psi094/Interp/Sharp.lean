import Psi094.Interp.Slope

/-! Integrate the pointwise derivative envelope instead of its maximum.
This gives the extra factor 1/(n+1) for every nonnegative frequency. -/
namespace Psi094.Interp
open Complex Finset Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem transfer_sharp {n : ℕ} {a h P γ : ℝ} {c : ℕ → ℝ}
    (hw : Weights n a h P c) (hg : 0 ≤ γ) :
    ‖transfer n a h c γ - 1‖ ≤ |P| * (|h| * γ)^n * γ / (n+1) := by
  let f (x : ℝ) := transfer n a h c x - 1
  let d (x : ℝ) := I * (P:ℂ) * expI (a*x) * (-expI (h*x)+1)^n
  let B (x : ℝ) := |P| * |h|^n * x^(n+1) / (n+1)
  let D (x : ℝ) := |P| * (|h| * x)^n
  have hd (x : ℝ) : HasDerivAt f (d x) x := (transfer_deriv hw x).sub_const 1
  have hB (x : ℝ) : HasDerivAt B (D x) x := by
    have he := ((hasDerivAt_pow (n+1) x).const_mul (|P| * |h|^n)).div_const ((n:ℝ)+1)
    refine he.congr_deriv ?_
    unfold D
    rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_pow]
    field_simp
  have h0 : ‖f 0‖ ≤ B 0 := by simp [f,B,transfer_zero hw]
  have bound (x : ℝ) (hx : x ∈ Set.Ico 0 γ) : ‖d x‖ ≤ D x := by
    unfold d D
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,norm_expI,one_mul,mul_one,norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ n) (abs_nonneg _)
    rw [neg_add_eq_sub,← expI_zero]
    refine (norm_expI_sub_expI_le _ _).trans ?_
    rw [zero_sub,abs_neg,abs_mul,abs_of_nonneg hx.1]
  have ht : ‖f γ‖ ≤ B γ := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) h0 hB bound ⟨hg,le_rfl⟩
  simpa only [f,B,pow_succ,mul_pow,mul_assoc] using ht

#print axioms transfer_sharp
end
end Psi094.Interp
