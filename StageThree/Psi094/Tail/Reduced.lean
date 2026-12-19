import Psi094.Tail.Partial
import Psi094.Tail.Block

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


/-- A pair of real-valued surrogates for the two full sums up to A.
    All terms use the same kernel height H. -/
def Approx (H A : ℕ) (f g : ℝ → ℝ → ℝ) (T D : ℝ) : Prop :=
  ∀ σ x : ℝ, 0 < σ → σ ≤ 2 → 1 ≤ x → Real.log x ≤ T →
    |total (gvZeroTermM σ H x) A - Real.sqrt x * f σ x| ≤ Real.sqrt x * D ∧
    |total (gvZeroTermm σ H x) A - Real.sqrt x * g σ x| ≤ Real.sqrt x * D

theorem Approx.extend {A B H : ℕ} {T D E : ℝ} {f g : ℝ → ℝ → ℝ}
    (ha : Approx H A f g T D) (he : Charge H A B E) :
    Approx H B f g T (D + E) := by
  intro σ x h0 h2 hx ht
  have v := ha σ x h0 h2 hx ht
  have u := he σ x h0 h2 (by linarith)
  have aux (F : ℂ → ℂ) (b : ℝ)
      (hb : |total F B - total F A| ≤ Real.sqrt x * E)
      (ha' : |total F A - b| ≤ Real.sqrt x * D) :
      |total F B - b| ≤ Real.sqrt x * (D + E) := by
    rw [mul_add,add_comm (Real.sqrt x * D)]
    exact (abs_sub_le _ (total F A) _).trans (add_le_add hb ha')
  exact ⟨aux _ _ u.1 v.1, aux _ _ u.2 v.2⟩

theorem of_list {A H : ℕ} (hAH : A ≤ H) (hH : 200 ≤ (H:ℝ))
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 A boxes) (T : ℝ) :
    Approx H A (fun σ x => gvBoxSumM σ H x boxes) (fun σ x => gvBoxSumm σ H x boxes)
      T (gvMidErrConstWeighted (H:ℝ) boxes T) :=
  fun _ _ h₀ h₂ hx ht => partial_sub_boxes_le h₀ h₂ hx ht hAH hH hval

theorem approx_psi {H lo hi : ℕ} {f g : ℝ → ℝ → ℝ} {D : ℝ} (hH : 200 ≤ (H : ℝ))
    (ha : Approx H H f g (Real.log (hi:ℝ)) D)
    (hlo : 3 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let σ := 1 + 1 / Real.log x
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
  have hlog_gt1 : 1 < Real.log x := by
    rw [← Real.exp_lt_exp, Real.exp_log hxPos]
    linarith [Real.exp_one_lt_d9]
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log x)]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    have : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hlog_gt1.le
    linarith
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

theorem weighted_psi
    {A H : ℕ} {E : ℝ} (hAH : A ≤ H) (he : Charge H A H E) (hHLo : 20000000000 ≤ (H : ℝ)) (hHHi : (H : ℝ) ≤ 40000000000)
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 A boxes)
    (hBound : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConstWeighted (H : ℝ) boxes (Real.log ((10 ^ 19 : ℕ) : ℝ)) + E
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + midErr ≤ 9399 / 10000 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + midErr ≤ 9399 / 10000) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  have hh : 200 ≤ (H : ℝ) := by linarith
  refine approx_psi hh ((of_list hAH hh hval _).extend he) (by norm_num) ?_
  intro x hlo hhi
  have hErr := gvErrConst_div_sqrt_le_1e_4 hlo hhi hHLo hHHi
  have ⟨hU, hD⟩ := hBound x hlo hhi
  constructor <;> linarith


#print axioms weighted_psi
#print axioms approx_psi

end
end Psi094.Tail
