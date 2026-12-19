import Opt.OSFFTBridgeCore

/-! Interpolating exponentials from evenly spaced samples. Instead of
    bounding each term of a Taylor series independently, differentiate in
    the frequency variable. The derivative is a single binomial power. -/
namespace Psi094.Interp
open Complex Finset Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def offset (a h : ℝ) (j : ℕ) := a + h * j

/-- Signed interpolation coefficients, shifted so that the target is 0. -/
structure Weights (n : ℕ) (a h P : ℝ) (c : ℕ → ℝ) : Prop where
  normalized : ∑ j ∈ range (n+1), c j = 1
  binomial : ∀ j ∈ range (n+1),
    c j * offset a h j = P * (-1)^j * (n.choose j:ℝ)

def transfer (n : ℕ) (a h : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ j ∈ range (n+1), (c j:ℂ) * expI (offset a h j * x)

private lemma point (b x : ℝ) :
    HasDerivAt (fun y : ℝ => expI (b*y)) (I * b * expI (b*x)) x := by
  have hr : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hu : HasDerivAt (fun y : ℝ => I * (b:ℂ) * (y:ℂ)) (I*b) x := by
    simpa using hr.const_mul (I*(b:ℂ))
  simpa only [expI, Complex.ofReal_mul, ← mul_assoc, mul_comm (Complex.exp _)] using hu.cexp

theorem transfer_zero {n : ℕ} {a h P : ℝ} {c : ℕ → ℝ} (hw : Weights n a h P c) :
    transfer n a h c 0 = 1 := by
  simp only [transfer,mul_zero,expI_zero,mul_one,← Complex.ofReal_sum,
    hw.normalized,Complex.ofReal_one]

theorem transfer_deriv {n : ℕ} {a h P : ℝ} {c : ℕ → ℝ} (hw : Weights n a h P c)
    (x : ℝ) : HasDerivAt (transfer n a h c)
      (I * (P:ℂ) * expI (a*x) * (-expI (h*x)+1)^n) x := by
  have hd := HasDerivAt.fun_sum (u := range (n+1))
      (A := fun j y => (c j:ℂ) * expI (offset a h j * y))
      (A' := fun j => (c j:ℂ) * (I * (offset a h j:ℂ) * expI (offset a h j * x)))
      (fun j _ => (point (offset a h j) x).const_mul (c j:ℂ))
  unfold transfer
  refine hd.congr_deriv ?_
  rw [add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hc := congrArg Complex.ofReal (hw.binomial j hj)
  push_cast at hc
  have hphase : expI (offset a h j * x) = expI (a*x) * expI (h*x)^j := by
    rw [offset, add_mul, expI_add]
    congr 1
    unfold expI
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hphase,one_pow,← neg_one_mul (expI _),mul_pow]
  calc _ = I * ((c j:ℂ) * (offset a h j:ℂ)) * expI (a*x) * expI (h*x)^j := by ring
       _ = _ := by rw [hc]; ring

theorem transfer_error {n : ℕ} {a h P L : ℝ} {c : ℕ → ℝ} (hw : Weights n a h P c)
    {ω : ℝ} (hω : |ω| ≤ L) :
    ‖transfer n a h c ω - 1‖ ≤ |P| * (|h| * L)^n * L := by
  have hL := (abs_nonneg _).trans hω
  have hbound : ∀ x ∈ Set.Icc (-L) L,
      ‖I * (P:ℂ) * expI (a*x) * (-expI (h*x)+1)^n‖ ≤ |P| * (|h| * L)^n := by
    intro x hx
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, norm_expI, one_mul, mul_one, norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ n) (abs_nonneg _)
    rw [neg_add_eq_sub, ← expI_zero]
    refine (norm_expI_sub_expI_le _ _).trans ?_
    rw [zero_sub, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg _)
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := transfer n a h c)
    (f' := fun x => I * (P:ℂ) * expI (a*x) * (-expI (h*x)+1)^n)
    (fun x _ => (transfer_deriv hw x).hasDerivWithinAt) hbound (convex_Icc (-L) L)
    (show (0:ℝ) ∈ Set.Icc (-L) L from ⟨neg_nonpos.mpr hL,hL⟩)
    (show ω ∈ Set.Icc (-L) L from abs_le.mp hω)
  rw [transfer_zero hw, sub_zero,Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hω (by positivity))

#print axioms transfer_error
end
end Psi094.Interp
