import Opt.Stage3BandlimitedWeighted

/-! Bounds for the two kernel coefficients near the upper edge.
    The apparent pole at the cutoff cancels before taking absolute values. -/
namespace Psi094.High
open Complex Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedWeighted
noncomputable section
set_option maxHeartbeats 500000

theorem small_denom {z : ℂ} (hz : ‖z‖ ≤ 3/10) :
    ‖cBernDenom z - 1‖ ≤ 17/30 * ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0, cBernDenom_zero]
  have he := Complex.exp_bound (x := -z) (by rw [norm_neg]; linarith) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have h1 : ‖1 - Complex.exp (-z) - z‖ ≤ 17/30 * ‖z‖ * ‖z‖ := by
    have eq : 1 - Complex.exp (-z) - z =
        -(Complex.exp (-z) - (1 + -z + z^2 / 2)) - z^2 / 2 := by ring
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖z‖)]
  have hpos := norm_pos_iff.mpr hz0
  rw [cBernDenom_eq hz0, div_sub_one hz0, norm_div]
  exact (div_le_iff₀ hpos).mpr h1

theorem small_denom_pos {z : ℂ} (hz : ‖z‖ ≤ 3/10) : 83/100 ≤ ‖cBernDenom z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (cBernDenom z)
  rw [norm_one, norm_sub_rev] at h
  linarith [small_denom hz]

theorem small_bern {z : ℂ} (hz : ‖z‖ ≤ 3/10) : ‖cBernPos z - 1‖ ≤ 7/10 * ‖z‖ := by
  have hden := small_denom_pos hz
  have hpos : 0 < ‖cBernDenom z‖ := by linarith
  have hne := norm_pos_iff.mp hpos
  have e : cBernPos z - 1 = (1 - cBernDenom z) / cBernDenom z := by
    rw [cBernPos]; field_simp
  rw [e, norm_div, norm_sub_rev, div_le_iff₀ hpos]
  nlinarith [small_denom hz, norm_nonneg z]

theorem reflect_bern {z : ℂ} (hz : ‖z‖ ≤ 3/10) : cBernPos (-z) = cBernPos z - z := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hden := small_denom_pos hz
  have hne : 1 - Complex.exp (-z) ≠ 0 := by
    intro h
    rw [cBernDenom_eq hz0, h, zero_div, norm_zero] at hden
    norm_num at hden
  have he : 1 - Complex.exp z ≠ 0 := by
    intro h
    apply hne
    rw [Complex.exp_neg, (sub_eq_zero.mp h).symm, inv_one, sub_self]
  have hm : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [cBernPos_eq_of_ne (neg_ne_zero.mpr hz0), cBernPos_eq_of_ne hz0, neg_neg]
  field_simp
  linear_combination hm

-- Rebase the shifted majorant identity from Opt.Stage3BandlimitedWeighted.
/-- Shifted complex Bernoulli coordinate `v(γ) = π/H - 2π i (1 - γ/H)` near the upper cutoff `γ = H`. -/
def edgeCoord (H γ : ℝ) : ℂ :=
  ((Real.pi / H : ℝ) : ℂ) - (((2 * Real.pi * (1 - γ / H) : ℝ) : ℂ)) * I

private lemma edgeCoord_ne_zero {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    edgeCoord H γ ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp [edgeCoord] at this
  have : 0 < Real.pi / H := div_pos Real.pi_pos hH
  linarith

private lemma exp_neg_edgeCoord {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ)) =
      Complex.exp (-edgeCoord H γ) := by
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have harg : -2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ) =
      -edgeCoord H γ + (-(2 * Real.pi * I)) := by
    dsimp only [edgeCoord]; push_cast; field_simp [hHC]; ring
  rw [harg, Complex.exp_add]
  have hper : Complex.exp (-(2 * (Real.pi : ℂ) * I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hper, mul_one]

private lemma major_shift {σ H : ℝ} (hH : 0 < H) (γ : ℝ) :
    gvKM_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I) =
      (I / (H : ℂ)) * (cBernPos (edgeCoord H γ) - (bernPos (2 * Real.pi * σ / H) : ℂ)) := by
  have hs0 : ((1 / 2 : ℂ) + (γ : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [gvKM_pos_eq_formula hH hs0, exp_neg_edgeCoord hH γ,
    cBernPos_eq_of_ne (edgeCoord_ne_zero hH γ)]
  have hnum : (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ)) =
      (I / (H : ℂ)) * edgeCoord H γ := by
    dsimp only [edgeCoord]; push_cast
    field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
  rw [hnum]; ring

private lemma minor_shift {σ H : ℝ} (hH : 0 < H) (γ : ℝ)
    (hz : ‖edgeCoord H γ‖ ≤ 3/10) (hu : ‖((2*Real.pi*σ/H : ℝ) : ℂ)‖ ≤ 3/10) :
    gvKm_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I) =
      (I / (H : ℂ)) * (cBernPos (-edgeCoord H γ) -
        cBernPos (-((2*Real.pi*σ/H : ℝ) : ℂ))) := by
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [reflect_bern hz, reflect_bern hu, cBernPos_ofReal]
  have h := major_shift (σ := σ) hH γ
  unfold gvKM_pos at h
  unfold gvKm_pos gvAm gvBm
  rw [show ∀ a b c d : ℂ, a-b+(c-d) = a+c-b-d from by intros; ring, h]
  unfold edgeCoord
  push_cast
  field_simp [hHC]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem edge_bounds {σ H γ : ℝ} (hH : 0 < H)
    (hz : ‖edgeCoord H γ‖ ≤ 3/10) (hu : ‖((2*Real.pi*σ/H : ℝ) : ℂ)‖ ≤ 3/10) :
    let B := (7/10 : ℝ) * (‖edgeCoord H γ‖ + ‖((2*Real.pi*σ/H : ℝ) : ℂ)‖) / H
    ‖gvKM_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ ≤ B ∧
    ‖gvKm_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ ≤ B := by
  have hb {z u : ℂ} (h1 : ‖z‖ ≤ 3/10) (h2 : ‖u‖ ≤ 3/10) :
      ‖(I / (H : ℂ)) * (cBernPos z - cBernPos u)‖ ≤ 7/10 * (‖z‖ + ‖u‖) / H := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH,
      div_mul_eq_mul_div, one_mul]
    refine div_le_div_of_nonneg_right ?_ hH.le
    have ht := norm_sub_le_norm_sub_add_norm_sub (cBernPos z) (1:ℂ) (cBernPos u)
    rw [norm_sub_rev 1] at ht
    linarith [small_bern h1, small_bern h2]
  dsimp only
  rw [major_shift hH γ, ← cBernPos_ofReal, minor_shift hH γ hz hu]
  refine ⟨hb hz hu, ?_⟩
  simpa only [norm_neg] using hb (z := -edgeCoord H γ) (u := -((2*Real.pi*σ/H : ℝ) : ℂ))
    (by rwa [norm_neg]) (by rwa [norm_neg])

end
end Psi094.High
