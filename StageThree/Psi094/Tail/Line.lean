import Psi094.Tail.Reduced

namespace Psi094.Tail
open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.OAIRHBridge OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real
open Buthe.Opt.Stage3BandlimitedWeighted

set_option maxHeartbeats 0
noncomputable section


/-! Shift the line of integration independently of the cutoff. The
approximation hypothesis already quantifies over the entire strip. -/
theorem approx_line {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2)
    {H lo hi : ℕ} {f g : ℝ → ℝ → ℝ} {D : ℝ} (hH : 200 ≤ (H : ℝ))
    (ha : Approx H H f g (Real.log (hi:ℝ)) D)
    (hlo : 3 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let err := D + gvErrConst σ (H : ℝ) x / Real.sqrt x
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          f σ x + err ≤ 47 / 50 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          g σ x + err ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi := by
  intro x hlo_x hx_hi
  have hlo3 : (3 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hxPos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxPos
  have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxPos.le
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have ht_le : Real.log x ≤ Real.log (hi : ℝ) := Real.log_le_log hxPos hx_hi
  obtain ⟨hSandLo, hSandHi⟩ := psi_gv_sandwich hσ1 hHpos (x := x) (by linarith)
  have hEF_M := explicit_formula_gvM_OAI_RH hσ1 hσ2 hH hx3
  have hEF_m := explicit_formula_gvm_OAI_RH hσ1 hσ2 hH hx3
  obtain ⟨hMid_M, hMid_m⟩ :=
    ha σ x (by linarith) hσ2 (by linarith) ht_le
  obtain ⟨hUp, hDn⟩ := hBound x hlo_x hx_hi
  unfold total at hMid_M hMid_m
  have hRe_M : |psiGVM σ (H : ℝ) x - x * bernPos (2 * Real.pi / (H : ℝ)) +
        (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re| ≤
      gvErrConst σ (H : ℝ) x := by
    refine le_trans ?_ hEF_M
    have hre : ((psiGVM σ (H : ℝ) x : ℂ) - (x : ℂ) * (bernPos (2 * Real.pi / (H : ℝ)) : ℂ) +
          ∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re =
        psiGVM σ (H : ℝ) x - x * bernPos (2 * Real.pi / (H : ℝ)) +
          (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re := by
      simp [Complex.mul_re]
    rw [← hre]; exact Complex.abs_re_le_norm _
  have hRe_m : |psiGVm σ (H : ℝ) x - x * bernNeg (2 * Real.pi / (H : ℝ)) +
        (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re| ≤
      gvErrConst σ (H : ℝ) x := by
    refine le_trans ?_ hEF_m
    have hre : ((psiGVm σ (H : ℝ) x : ℂ) - (x : ℂ) * (bernNeg (2 * Real.pi / (H : ℝ)) : ℂ) +
          ∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re =
        psiGVm σ (H : ℝ) x - x * bernNeg (2 * Real.pi / (H : ℝ)) +
          (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re := by
      simp [Complex.mul_re]
    rw [← hre]; exact Complex.abs_re_le_norm _
  have hmul_err : Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) = gvErrConst σ (H : ℝ) x := by
    field_simp [hsq_pos.ne']
  rw [abs_le]
  constructor
  · have hdn_mul := mul_le_mul_of_nonneg_left hDn hsq_pos.le
    have hlhs : Real.sqrt x * (Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          g σ x +
          (D + gvErrConst σ (H : ℝ) x / Real.sqrt x)) =
        x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) + Real.sqrt x * g σ x +
          Real.sqrt x * D + gvErrConst σ (H : ℝ) x := by
      calc Real.sqrt x * (Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
              g σ x +
              (D + gvErrConst σ (H : ℝ) x / Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
              Real.sqrt x * g σ x +
              Real.sqrt x * D +
              Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) := by ring
        _ = _ := by rw [hsq_sq, hmul_err]
    rw [hlhs] at hdn_mul
    linarith [(abs_le.mp hRe_m).1, (abs_le.mp hMid_m).2, hSandLo, hdn_mul]
  · have hup_mul := mul_le_mul_of_nonneg_left hUp hsq_pos.le
    have hlhs : Real.sqrt x * (Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          f σ x +
          (D + gvErrConst σ (H : ℝ) x / Real.sqrt x)) =
        x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) - Real.sqrt x * f σ x +
          Real.sqrt x * D + gvErrConst σ (H : ℝ) x := by
      calc Real.sqrt x * (Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
              f σ x +
              (D + gvErrConst σ (H : ℝ) x / Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
              Real.sqrt x * f σ x +
              Real.sqrt x * D +
              Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) := by ring
        _ = _ := by rw [hsq_sq, hmul_err]
    rw [hlhs] at hup_mul
    linarith [(abs_le.mp hRe_M).2, (abs_le.mp hMid_M).1, hSandHi, hup_mul]

#print axioms approx_line
end
end Psi094.Tail

