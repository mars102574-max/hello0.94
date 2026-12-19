import Psi094.Tail.Reduced
import Opt.Stage3BandlimitedEndToEnd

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

open Complex Real Buthe
open Buthe.StageTwo Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3EndToEndKernel Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.OneShotZeroBracket
open scoped Real
open Buthe.Opt.Stage3BandlimitedEndToEnd
theorem grouped_psi
    {A H den limQ30 : ℕ} {E : ℝ} (hAH : A ≤ H) (he : Charge H A H E)
    (hHLo : 20000000000 ≤ (H : ℝ)) (hHHi : (H : ℝ) ≤ 40000000000)
    (hden : 0 < den)
    {bs : List MidErrBand}
    (hgood : ∀ b ∈ bs, b.Good den)
    (hval : ValidWideZeroList 0 A ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)))
    (hmid : checkGVMidErrWeightedRatQ30 H 44 den limQ30 (bs.map MidErrBand.virtualBox) = true)
    (hBound : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let boxes := (bs.flatMap MidErrBand.rows).map (wideBoxOfRat den);
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + (limQ30 : ℝ) / (2:ℝ)^30 + E ≤ 9399 / 10000 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + (limQ30 : ℝ) / (2:ℝ)^30 + E ≤ 9399 / 10000) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  have hlog0 : 0 ≤ Real.log ((10 ^ 19 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hlog44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ ((44 : ℕ) : ℝ) := by
    have := log_1e19_le_gv_tHi; push_cast; linarith
  have hHpos : 0 < H := by
    have : (0 : ℝ) < (H : ℝ) := by linarith
    exact_mod_cast this
  have hmidR := gvMidErrConstWeighted_grouped_sound hden hHpos hlog0 hlog44 hgood hmid
  change _ ≤ (limQ30 : ℝ) / (2:ℝ)^30 at hmidR
  refine weighted_psi hAH he hHLo hHHi hval fun x hxLo hxHi => ?_
  have ⟨hU, hD⟩ := hBound x hxLo hxHi
  constructor <;> linarith


#print axioms grouped_psi

end
end Psi094.Tail
