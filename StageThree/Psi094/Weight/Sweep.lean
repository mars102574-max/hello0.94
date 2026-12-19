import Psi094.Weight.Freeze
import Psi094.Tail.Counts

/-! The effective input to a Fourier sweep consists of two fixed
coefficients per ordinate and their one common phase. Both channels
are bounded in terms of the true count, including multiplicities. -/
namespace Psi094.Weight
open Complex Buthe Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3BandlimitedCert Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def wave (t γ : ℝ) (a : ℂ) : ℝ :=
  (Complex.exp (((γ*t:ℝ):ℂ)*I) * a).re

def sweep (H t : ℝ) (bs : List ZeroBox) (a : ℝ → ℂ) : ℝ :=
  2 * (bs.map fun b => (b.multiplicity:ℝ) *
    wave t (boxClampedMid H b) (a (boxClampedMid H b))).sum

theorem wave_dist (t γ : ℝ) (a b : ℂ) :
    |wave t γ a - wave t γ b| ≤ ‖a-b‖ := by
  rw [wave,wave,← sub_re,← mul_sub]
  exact (abs_re_le_norm _).trans (by rw [norm_mul,norm_exp_ofReal_mul_I,one_mul])

lemma sweep_dist {H t r : ℝ} {a b : ℝ → ℂ} (hH : 0 ≤ H)
    (h : ∀ γ : ℝ, 0 ≤ γ → γ ≤ H → ‖a γ-b γ‖ ≤ r) (bs : List ZeroBox) :
    |sweep H t bs a - sweep H t bs b| ≤ 2*(bs.map fun v => (v.multiplicity:ℝ)).sum*r := by
  induction bs with
  | nil => simp [sweep]
  | cons v vs ih =>
    set y := boxClampedMid H v
    have hy0 : 0 ≤ y := le_max_left _ _
    have hy : y ≤ H := max_le hH (min_le_left _ _)
    have hh := (wave_dist t y (a y) (b y)).trans (h y hy0 hy)
    have hh' : |(2*(v.multiplicity:ℝ))*(wave t y (a y)-wave t y (b y))| ≤
        2*(v.multiplicity:ℝ)*r := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*v.multiplicity)]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have e (f : ℝ → ℂ) : sweep H t (v::vs) f =
        2*(v.multiplicity:ℝ)*wave t y (f y) + sweep H t vs f := by
      simp only [sweep,List.map_cons,List.sum_cons,mul_add,mul_assoc,y]
    rw [e,e,add_sub_add_comm,← mul_sub,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans ((add_le_add hh' ih).trans (by ring_nf;exact le_rfl))

theorem sweep_error {H σ x : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hH : 200 ≤ H) (hs : 0 < σ) (hs2 : σ ≤ 2)
    (hv : ValidWideZeroList 0 A bs) :
    |gvBoxSumM σ H x bs - sweep H (Real.log x) bs (frozen piC H)| ≤
      2*((positive A).card:ℝ)*rate H ∧
    |gvBoxSumm σ H x bs - sweep H (Real.log x) bs (frozen (-piC) H)| ≤
      2*((positive A).card:ℝ)*rate H := by
  have hc : ((positive A).card:ℝ) = (bs.map fun v => (v.multiplicity:ℝ)).sum := by
    rw [positive,card_pos_zerosUpTo_of_validWideZeroList hv]
    simp [Function.comp_def]
  rw [hc]
  exact ⟨sweep_dist (a:=fun γ => gvKM_pos σ H (line γ))
      (b:=frozen piC H) (t:=Real.log x) (by linarith)
      (fun _ hg hu => freezeM hH hs hs2 hg hu) bs,
    sweep_dist (a:=fun γ => gvKm_pos σ H (line γ))
      (b:=frozen (-piC) H) (t:=Real.log x) (by linarith)
      (fun _ hg hu => freezem hH hs hs2 hg hu) bs⟩

#print axioms sweep_error
end
end Psi094.Weight
