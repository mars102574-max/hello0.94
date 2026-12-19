import Psi094.Tail.Sharp
import Psi094.Tail.Count

/-! Estimate a whole block of undisclosed ordinates at the upper edge of
    the Graham–Vaaler kernel. The constant accounts for the small residual
    even when the imaginary part is exactly H. -/
namespace Psi094.Tail
open Complex Buthe.Opt.Stage3BandlimitedFormula Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3ContourBounds
open Buthe.Opt.OAIRHBridge OAI.NumberTheory.ExtendedRiemannHypothesis
open Psi094.High (edgeCoord)
noncomputable section
set_option maxHeartbeats 900000

theorem near_edge {σ H a γ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hH : 10000 ≤ H)
    (hw : 73 * H ≤ 75 * a) (ha : a ≤ γ) (hb : γ ≤ H) :
    let B := (19 / 5 : ℝ) * (H - a + 3) / H^2
    ‖gvKM_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ ≤ B ∧
    ‖gvKm_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ ≤ B := by
  have hp : 0 < H := by linarith
  have hπ := Real.pi_lt_d4
  have hz : ‖edgeCoord H γ‖ ≤ (Real.pi + 2 * Real.pi * (H - a)) / H := by
    unfold edgeCoord
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hn : 0 ≤ 1 - γ/H := sub_nonneg.mpr ((div_le_one hp).mpr hb)
    rw [abs_of_pos (div_pos Real.pi_pos hp),abs_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.pi_pos]
  have hu : ‖((2*Real.pi*σ/H : ℝ) : ℂ)‖ ≤ 4 * Real.pi / H := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hp.le
  have hd : (Real.pi + 2 * Real.pi * (H - a)) / H ≤ 17/100 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hπ.le (show 0 ≤ H-a by linarith)]
  have hl : 4 * Real.pi / H ≤ 17/100 := (div_le_iff₀ hp).mpr (by linarith)
  have he := edge_bounds (σ := σ) (γ := γ) hp (hz.trans hd) (hu.trans hl)
  have hnum : (3/5:ℝ) * (‖edgeCoord H γ‖ + ‖((2*Real.pi*σ/H : ℝ) : ℂ)‖) / H ≤
      (19/5:ℝ) * (H-a+3) / H^2 := by
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hz hu) (by norm_num : (0:ℝ) ≤ 3/5)) hp.le) ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hπ.le (show 0 ≤ H-a by linarith)]
  exact ⟨he.1.trans hnum,he.2.trans hnum⟩

def total (T : ℂ → ℂ) (a : ℕ) : ℝ :=
  (∑ i ∈ zerosUpTo (a:ℝ), T (riemannXiZeros i)).re

def SymmetricTerm (T : ℂ → ℂ) : Prop :=
  ∀ ρ : ℂ, ρ ≠ 0 → ρ.im ≠ 0 → T (starRingEnd ℂ ρ) = starRingEnd ℂ (T ρ)

theorem total_pos (T : ℂ → ℂ) (h : SymmetricTerm T) (a : ℕ) :
    total T a = 2 * ∑ i ∈ positive a, (T (riemannXiZeros i)).re := by
  classical
  let J := (zerosUpTo (a:ℝ)).filter (fun i => (riemannXiZeros i).im < 0)
  have hdisj : Disjoint (positive a) J := Finset.disjoint_left.mpr fun i h1 h2 =>
    (not_lt_of_ge (mem_positive.mp h1).1.le) (Finset.mem_filter.mp h2).2
  have hun : zerosUpTo (a:ℝ) = positive a ∪ J := by
    ext i
    simp only [positive, J, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (riemannXiZeros_im_ne_zero i) with hlt | hgt
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  obtain ⟨e, he⟩ := exists_equiv_riemannXiZeros_conj
  have hneg : J = (positive a).image e := by
    ext j
    simp only [J, positive, Finset.mem_image, Finset.mem_filter, mem_zerosUpTo]
    constructor
    · rintro ⟨hab, hn⟩
      have heq := he (e.symm j)
      rw [e.apply_symm_apply] at heq
      have him : (riemannXiZeros (e.symm j)).im = -(riemannXiZeros j).im := by
        have := congrArg Complex.im heq
        simp at this
        linarith
      exact ⟨e.symm j, ⟨by rwa [him, abs_neg], by linarith⟩, e.apply_symm_apply j⟩
    · rintro ⟨i, ⟨hab, hp⟩, rfl⟩
      rw [he i, Complex.conj_im, abs_neg]
      exact ⟨hab, by linarith⟩
  rw [total,hun, Finset.sum_union hdisj, Complex.add_re, hneg,
    Finset.sum_image (fun _ _ _ _ h' => e.injective h'), Complex.re_sum, Complex.re_sum]
  have he' : ∑ i ∈ positive a, (T (riemannXiZeros (e i))).re =
      ∑ i ∈ positive a, (T (riemannXiZeros i)).re :=
    Finset.sum_congr rfl fun i _ => by
      rw [he i, h _ (riemannXiZeros_ne_zero i) (riemannXiZeros_im_ne_zero i), Complex.conj_re]
  rw [he',two_mul]

theorem difference_bound {T : ℂ → ℂ} {a b : ℕ} {D : ℝ}
    (h : SymmetricTerm T) (hab : a ≤ b)
    (ht : ∀ i ∈ strip a b, ‖T (riemannXiZeros i)‖ ≤ D) :
    |total T b - total T a| ≤ 2 * (strip a b).card * D := by
  classical
  rw [total_pos T h b,total_pos T h a, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hs : ∑ i ∈ strip a b, (T (riemannXiZeros i)).re =
      ∑ i ∈ positive b, (T (riemannXiZeros i)).re - ∑ i ∈ positive a, (T (riemannXiZeros i)).re := by
    exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (positive_mono hab))
  rw [← hs,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
    (fun i hi => (Complex.abs_re_le_norm _).trans (ht i hi))

theorem factor_norm {x : ℝ} (hx : 0 < x) (i : RiemannXiZerosIndex) :
    ‖Complex.exp (riemannXiZeros i * (Real.log x : ℂ))‖ = Real.sqrt x := by
  rw [Complex.norm_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  simp [riemannXiZeros_re_eq_half i]
  ring

#print axioms near_edge
#print axioms difference_bound
end
end Psi094.Tail
