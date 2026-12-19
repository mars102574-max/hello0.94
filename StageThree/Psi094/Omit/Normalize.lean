import Psi094.Tail.Terms

/-! Evaluate a positive strip by subtracting normalized prefixes. -/
namespace Psi094.Omit
open Complex Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3ContourBounds Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {a b : ℕ} {x σ H : ℝ}

private lemma pull_sqrt (hx : 0 < x) (γ : ℝ) :
    Complex.exp (((1/2:ℂ) + (γ:ℂ)*I) * (Real.log x : ℂ)) =
      (Real.sqrt x:ℂ) * Complex.exp (((γ * Real.log x:ℝ):ℂ)*I) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx, Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma project_term (hx : 0 < x) (i : RiemannXiZerosIndex)
    (hp : 0 < (riemannXiZeros i).im) :
    (gvZeroTermM σ H x (riemannXiZeros i)).re =
        Real.sqrt x * gvBoxTermM σ H x (riemannXiZeros i).im ∧
    (gvZeroTermm σ H x (riemannXiZeros i)).re =
        Real.sqrt x * gvBoxTermm σ H x (riemannXiZeros i).im := by
  generalize he : (riemannXiZeros i).im = γ
  have hline : riemannXiZeros i = (1/2:ℂ) + (γ:ℂ)*I := by
    apply Complex.ext <;> simp [he,riemannXiZeros_re_eq_half i]
  simp only [gvZeroTermM,gvZeroTermm,hp,ite_true]
  rw [hline,pull_sqrt hx]
  simp only [gvBoxTermM,gvBoxTermm,mul_assoc,Complex.re_ofReal_mul,and_self]

private theorem normalize (hab : a ≤ b) {T : ℂ → ℂ} (hs : SymmetricTerm T)
    {F : ℝ → ℝ} (hx : 0 < x)
    (ht : ∀ i : RiemannXiZerosIndex, 0 < (riemannXiZeros i).im →
       (T (riemannXiZeros i)).re = Real.sqrt x * F (riemannXiZeros i).im) :
    total T b / Real.sqrt x - total T a / Real.sqrt x =
      2 * ∑ i ∈ strip a b, F (riemannXiZeros i).im := by
  have h := Real.sqrt_pos.mpr hx
  have hcut : (∑ i ∈ strip a b, (T (riemannXiZeros i)).re) =
      (∑ i ∈ positive b, (T (riemannXiZeros i)).re) -
      (∑ i ∈ positive a, (T (riemannXiZeros i)).re) :=
    eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (positive_mono hab))
  have hh : (∑ i ∈ strip a b, (T (riemannXiZeros i)).re) =
      Real.sqrt x * ∑ i ∈ strip a b, F (riemannXiZeros i).im := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => ht i
      (mem_positive.mp (Finset.mem_sdiff.mp hi).1).1
  rw [total_pos T hs b,total_pos T hs a,← sub_div,← mul_sub,← hcut,hh]
  field_simp

theorem first (hab : a ≤ b) (hH : 0 < H) (hx : 0 < x) (σ : ℝ) :
    total (gvZeroTermM σ H x) b / Real.sqrt x - total (gvZeroTermM σ H x) a / Real.sqrt x =
      2 * ∑ i ∈ strip a b, gvBoxTermM σ H x (riemannXiZeros i).im :=
  normalize hab (fun _ h0 h1 => gvZeroTermM_conj_w hH h0 h1) hx
    (fun i hi => (project_term (H:=H) (σ:=σ) hx i hi).1)

theorem second (hab : a ≤ b) (hH : 0 < H) (hx : 0 < x) (σ : ℝ) :
    total (gvZeroTermm σ H x) b / Real.sqrt x - total (gvZeroTermm σ H x) a / Real.sqrt x =
      2 * ∑ i ∈ strip a b, gvBoxTermm σ H x (riemannXiZeros i).im :=
  normalize hab (fun _ h0 h1 => gvZeroTermm_conj_w hH h0 h1) hx
    (fun i hi => (project_term (H:=H) (σ:=σ) hx i hi).2)

#print axioms first
#print axioms second
end
end Psi094.Omit

