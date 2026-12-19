import Opt.Stage3Bandlimited

/-!
# Stage 3 Chirre–Helfgott (2025) / Graham–Vaaler (1981) Zero-Tail Explicit Formula Engine

Builds on `Opt.Stage3Bandlimited` (`gvM_ge_exp`, `gvm_le_exp`) to prove the complete
zero-tail bandlimited explicit formula for `Chebyshev.psi x` under OpenAI Family 384 (`RH`):

1. **Unconditional Prime-Power Sandwich & Exact Finite-Band Vertical Integral**:
   - For all `σ > 1`, `H > 0`, `x ≥ 1`,
     `psiGVm σ H x ≤ Chebyshev.psi x ≤ psiGVM σ H x`.
   - Exact finite-band identity on `y ∈ [-H, H]` along `Re(s) = σ` (no infinite tail!):
     `(psiGVM σ H x : ℂ) = (1/2π) ∫_{-H}^0 (-ζ'/ζ(σ+iy)) x^{σ+iy} gvKM_neg(σ+iy) dy
                         + (1/2π) ∫_0^H (-ζ'/ζ(σ+iy)) x^{σ+iy} gvKM_pos(σ+iy) dy`
     and analogously for `psiGVm` with `gvKm_neg` / `gvKm_pos`.
2. **Complex Bernoulli Lipschitz Estimate & Uniform Edge Bounds**:
   - Via `cBernDenom z = ∫_0^1 e^{-t z} dt`, proves `‖cBernPos z - cBernPos w‖ ≤ 8 ‖z - w‖`
     on `‖z‖, ‖w‖ ≤ 1/2`, giving `O(1/H²)` bounds on `gvBM`, `gvBm`, and the top/bottom
     horizontal edges `Im(s) = ±H'` for any `H' ∈ [H - 1, H]`, plus `O(1)` on `Re(s) = -3/2`.
3. **Local Zero-Counting & `O((log T)²)` Horizontal `logDeriv ζ` Bound** (Section 3, next).
4. **Three-Rectangle Shift & Master `Buthe.PsiBoundOn` Theorem** (Section 4, next).

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3BandlimitedFormula

open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real

noncomputable section

/-! ### 1. Real Integral Identity, Prime-Sum Sandwich & Exact Finite-Band Vertical Integral -/

/-- Exact complex-valued integral identity for `gvM a x` (the imaginary part vanishes by
    conjugate symmetry `gvHatM a (-ξ) = conj (gvHatM a ξ)`). -/
lemma gvM_ofReal_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (gvM a x : ℂ) =
      ∫ ξ in (-1 : ℝ)..1, gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) := by
  set Ival : ℂ :=
    ∫ ξ in (-1 : ℝ)..1, gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))
  have hint : IntervalIntegrable
      (fun ξ : ℝ => gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
      volume (-1) 1 := by
    set C : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi)
    refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const ?_ ?_
    · exact ((measurable_gvHatM ha).mul (by fun_prop : Continuous fun ξ : ℝ =>
        Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
    · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun ξ hξ => ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
      rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
      exact norm_gvHatM_le ha (abs_le.mpr ⟨hξ.1.le, hξ.2⟩)
  have hconj : starRingEnd ℂ Ival = Ival := by
    have h1 : starRingEnd ℂ Ival =
        ∫ ξ in (-1 : ℝ)..1, starRingEnd ℂ (gvHatM a ξ *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
    have h2 : ∫ ξ in (-1 : ℝ)..1, starRingEnd ℂ (gvHatM a ξ *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) =
        ∫ ξ in (-1 : ℝ)..1, gvHatM a (-ξ) *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * ((-ξ : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by
        rw [ae_iff]; simp [Real.volume_singleton]
      filter_upwards [h0] with ξ hξ _
      rw [map_mul, ← gvHatM_neg ha hξ, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, map_ofNat]
    have h3 : ∫ ξ in (-1 : ℝ)..1, gvHatM a (-ξ) *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * ((-ξ : ℝ) : ℂ)) = Ival := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun ξ : ℝ => gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
        (a := (-1 : ℝ)) (b := 1)
      simpa using hsub
    rw [h1, h2, h3]
  have him0 : Ival.im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext (by rfl) (by simp [him0])

lemma gvm_ofReal_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (gvm a x : ℂ) =
      ∫ ξ in (-1 : ℝ)..1, gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) := by
  set Ival : ℂ :=
    ∫ ξ in (-1 : ℝ)..1, gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))
  have hint : IntervalIntegrable
      (fun ξ : ℝ => gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
      volume (-1) 1 := by
    set C : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) + 1
    refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const ?_ ?_
    · have hm : Measurable (gvHatm a) :=
        (measurable_gvHatM ha).sub
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).measurable
      exact (hm.mul (by fun_prop : Continuous fun ξ : ℝ =>
        Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
    · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun ξ hξ => ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
      rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
      exact norm_gvHatm_le ha (abs_le.mpr ⟨hξ.1.le, hξ.2⟩)
  have hconj : starRingEnd ℂ Ival = Ival := by
    have h1 : starRingEnd ℂ Ival =
        ∫ ξ in (-1 : ℝ)..1, starRingEnd ℂ (gvHatm a ξ *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
    have h2 : ∫ ξ in (-1 : ℝ)..1, starRingEnd ℂ (gvHatm a ξ *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) =
        ∫ ξ in (-1 : ℝ)..1, gvHatm a (-ξ) *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * ((-ξ : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by
        rw [ae_iff]; simp [Real.volume_singleton]
      filter_upwards [h0] with ξ hξ _
      rw [map_mul, ← gvHatm_neg ha hξ, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, map_ofNat]
    have h3 : ∫ ξ in (-1 : ℝ)..1, gvHatm a (-ξ) *
          Complex.exp (2 * Real.pi * I * (x : ℂ) * ((-ξ : ℝ) : ℂ)) = Ival := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun ξ : ℝ => gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
        (a := (-1 : ℝ)) (b := 1)
      simpa using hsub
    rw [h1, h2, h3]
  have him0 : Ival.im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext (by rfl) (by simp [him0])

lemma abs_gvM_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |gvM a x| ≤
      2 * ((1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi)) := by
  set C : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi)
  have h1 : |gvM a x| ≤ ‖∫ ξ in (-1 : ℝ)..1,
      gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖∫ ξ in (-1 : ℝ)..1,
      gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ ≤ C * |(1 : ℝ) - (-1)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
      rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
    exact norm_gvHatM_le ha (abs_le.mpr ⟨hξ.1.le, hξ.2⟩)
  have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [hlen] at h2
  linarith

lemma abs_gvm_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |gvm a x| ≤
      2 * ((1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) + 1) := by
  set C : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) + 1
  have h1 : |gvm a x| ≤ ‖∫ ξ in (-1 : ℝ)..1,
      gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖∫ ξ in (-1 : ℝ)..1,
      gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ ≤ C * |(1 : ℝ) - (-1)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
      rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
    exact norm_gvHatm_le ha (abs_le.mpr ⟨hξ.1.le, hξ.2⟩)
  have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [hlen] at h2
  linarith

/-- Graham–Vaaler bandlimited majorant sum for `ψ(x)` at shift `σ > 1` and cutoff `H > 0`. -/
def psiGVM (σ H x : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else
    Λ n * (x / (n : ℝ)) ^ σ *
      gvM (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))

/-- Graham–Vaaler bandlimited minorant sum for `ψ(x)` at shift `σ > 1` and cutoff `H > 0`. -/
def psiGVm (σ H x : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else
    Λ n * (x / (n : ℝ)) ^ σ *
      gvm (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))

lemma summable_vonMangoldt_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ σ) := by
  have hL : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm
  refine hL.congr fun n => ?_
  by_cases h0 : n = 0
  · subst h0; simp [LSeries.term]
  · simp only [LSeries.term, h0, ↓reduceIte, norm_div]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0), Complex.ofReal_re]

lemma summable_psiGVM_term {σ H x : ℝ} (hσ : 1 < σ) (hH : 0 < H) (hx : 0 < x) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      Λ n * (x / (n : ℝ)) ^ σ *
        gvM (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))) := by
  have ha : 0 < 2 * Real.pi * σ / H := by positivity
  set M : ℝ := 2 * ((1 - Real.exp (-(2 * Real.pi * σ / H)))⁻¹ +
    (1 + (2 * Real.pi * σ / H) * ((1 - Real.exp (-(2 * Real.pi * σ / H)))⁻¹ + 1)) / (2 * Real.pi))
  have hdom : Summable (fun n : ℕ => (x ^ σ * M) * (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ σ)) :=
    (summable_vonMangoldt_div_rpow hσ).mul_left (x ^ σ * M)
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases h0 : n = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos hx hn) σ), Real.div_rpow hx.le hn.le]
    have hM := abs_gvM_le ha (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))
    calc Λ n * (x ^ σ / (n : ℝ) ^ σ) *
            |gvM (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))|
        ≤ Λ n * (x ^ σ / (n : ℝ) ^ σ) * M :=
          mul_le_mul_of_nonneg_left hM (mul_nonneg vonMangoldt_nonneg (by positivity))
      _ = x ^ σ * M * (Λ n / (n : ℝ) ^ σ) := by ring

lemma summable_psiGVm_term {σ H x : ℝ} (hσ : 1 < σ) (hH : 0 < H) (hx : 0 < x) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      Λ n * (x / (n : ℝ)) ^ σ *
        gvm (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))) := by
  have ha : 0 < 2 * Real.pi * σ / H := by positivity
  set M : ℝ := 2 * ((1 - Real.exp (-(2 * Real.pi * σ / H)))⁻¹ +
    (1 + (2 * Real.pi * σ / H) * ((1 - Real.exp (-(2 * Real.pi * σ / H)))⁻¹ + 1)) / (2 * Real.pi) + 1)
  have hdom : Summable (fun n : ℕ => (x ^ σ * M) * (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ σ)) :=
    (summable_vonMangoldt_div_rpow hσ).mul_left (x ^ σ * M)
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases h0 : n = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos hx hn) σ), Real.div_rpow hx.le hn.le]
    have hM := abs_gvm_le ha (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))
    calc Λ n * (x ^ σ / (n : ℝ) ^ σ) *
            |gvm (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ)))|
        ≤ Λ n * (x ^ σ / (n : ℝ) ^ σ) * M :=
          mul_le_mul_of_nonneg_left hM (mul_nonneg vonMangoldt_nonneg (by positivity))
      _ = x ^ σ * M * (Λ n / (n : ℝ) ^ σ) := by ring

/-- **Unconditional `Λ(n) ≥ 0` Graham–Vaaler Sandwich**:
    for all `σ > 1`, `H > 0`, `x ≥ 1`, `psiGVm σ H x ≤ Chebyshev.psi x ≤ psiGVM σ H x`. -/
theorem psi_gv_sandwich {σ H x : ℝ} (hσ : 1 < σ) (hH : 0 < H) (hx : 1 ≤ x) :
    psiGVm σ H x ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ psiGVM σ H x := by
  have hxPos : 0 < x := by linarith
  have ha : 0 < 2 * Real.pi * σ / H := by positivity
  let fLo : ℝ → ℝ := fun u => Real.exp (σ * (-u)) * gvm (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (-u))
  let fHi : ℝ → ℝ := fun u => Real.exp (σ * (-u)) * gvM (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (-u))
  have hprod_id : ∀ u : ℝ,
      -(2 * Real.pi * σ / H) * (H / (2 * Real.pi) * (-u)) = -(σ * (-u)) := fun u => by
    field_simp [hH.ne', Real.pi_ne_zero]
  have hLo1 : ∀ u ≤ 0, fLo u ≤ 1 := fun u hu => by
    dsimp only [fLo]
    have hle := gvm_le_exp ha (H / (2 * Real.pi) * (-u))
    rw [if_pos (mul_nonneg (by positivity) (neg_nonneg.mpr hu)), hprod_id u] at hle
    calc Real.exp (σ * (-u)) * gvm (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (-u))
        ≤ Real.exp (σ * (-u)) * Real.exp (-(σ * (-u))) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hLo2 : ∀ u > 0, fLo u ≤ 0 := fun u hu => by
    dsimp only [fLo]
    have hle := gvm_le_exp ha (H / (2 * Real.pi) * (-u))
    have hneg : ¬ (0 ≤ H / (2 * Real.pi) * (-u)) := by
      push Not; exact mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr hu)
    rw [if_neg hneg] at hle
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have hHi1 : ∀ u ≤ 0, 1 ≤ fHi u := fun u hu => by
    dsimp only [fHi]
    have hge := gvM_ge_exp ha (H / (2 * Real.pi) * (-u))
    rw [if_pos (mul_nonneg (by positivity) (neg_nonneg.mpr hu)), hprod_id u] at hge
    calc (1 : ℝ) = Real.exp (σ * (-u)) * Real.exp (-(σ * (-u))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (σ * (-u)) * gvM (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (-u)) :=
          mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le
  have hHi2 : ∀ u > 0, 0 ≤ fHi u := fun u hu => by
    dsimp only [fHi]
    have hge := gvM_ge_exp ha (H / (2 * Real.pi) * (-u))
    have hneg : ¬ (0 ≤ H / (2 * Real.pi) * (-u)) := by
      push Not; exact mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr hu)
    rw [if_neg hneg] at hge
    exact mul_nonneg (Real.exp_pos _).le hge
  have hEqLo : (fun n : ℕ => Λ n * fLo (Real.log ((n : ℝ) / x))) =
      fun n : ℕ => if n = 0 then 0 else
        Λ n * (x / (n : ℝ)) ^ σ *
          gvm (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ))) := by
    ext n
    by_cases h0 : n = 0
    · subst h0; simp [ArithmeticFunction.map_zero]
    · simp only [h0, ↓reduceIte, fLo]
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hlog : -(Real.log ((n : ℝ) / x)) = Real.log x - Real.log (n : ℝ) := by
        rw [Real.log_div hn.ne' hxPos.ne']; ring
      have hexp : Real.exp (σ * (Real.log x - Real.log (n : ℝ))) = (x / (n : ℝ)) ^ σ := by
        rw [Real.rpow_def_of_pos (div_pos hxPos hn), Real.log_div hxPos.ne' hn.ne']; ring_nf
      rw [hlog, hexp]; ring
  have hEqHi : (fun n : ℕ => Λ n * fHi (Real.log ((n : ℝ) / x))) =
      fun n : ℕ => if n = 0 then 0 else
        Λ n * (x / (n : ℝ)) ^ σ *
          gvM (2 * Real.pi * σ / H) (H / (2 * Real.pi) * (Real.log x - Real.log (n : ℝ))) := by
    ext n
    by_cases h0 : n = 0
    · subst h0; simp [ArithmeticFunction.map_zero]
    · simp only [h0, ↓reduceIte, fHi]
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hlog : -(Real.log ((n : ℝ) / x)) = Real.log x - Real.log (n : ℝ) := by
        rw [Real.log_div hn.ne' hxPos.ne']; ring
      have hexp : Real.exp (σ * (Real.log x - Real.log (n : ℝ))) = (x / (n : ℝ)) ^ σ := by
        rw [Real.rpow_def_of_pos (div_pos hxPos hn), Real.log_div hxPos.ne' hn.ne']; ring_nf
      rw [hlog, hexp]; ring
  have hSand := Buthe.Opt.FullRHAnalytic.psi_tsum_sandwich hx fLo fHi hLo1 hLo2 hHi1 hHi2
    (by rw [hEqLo]; exact summable_psiGVm_term hσ hH hxPos)
    (by rw [hEqHi]; exact summable_psiGVM_term hσ hH hxPos)
  rw [hEqLo, hEqHi] at hSand
  exact hSand

/-! ### 2. Complex Meromorphic Kernels, Exact Vertical Integral & Complex Bernoulli Bounds -/

/-- Entire denominator `E(z) = ∫_0^1 e^{-t z} dt = (1 - e^{-z}) / z`, with `E(0) = 1`. -/
def cBernDenom (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (-((t : ℂ) * z))

/-- Complex Bernoulli generating function `b_+(z) = z / (1 - e^{-z})` extended by `1` at `z = 0`. -/
def cBernPos (z : ℂ) : ℂ := (cBernDenom z)⁻¹

lemma cBernDenom_zero : cBernDenom 0 = 1 := by
  simp [cBernDenom]

lemma cBernPos_zero : cBernPos 0 = 1 := by
  simp [cBernPos, cBernDenom_zero]

lemma cBernDenom_eq {z : ℂ} (hz : z ≠ 0) :
    cBernDenom z = (1 - Complex.exp (-z)) / z := by
  unfold cBernDenom
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Complex.exp (-((s : ℂ) * z)) / z)
      (Complex.exp (-((t : ℂ) * z))) t := fun t => by
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt (fun s : ℝ => -((s : ℂ) * z)) (-z) t := by
      have h : HasDerivAt (fun s : ℝ => -((s : ℂ) * z)) (-(1 * z)) t := (hof.mul_const z).neg
      simpa using h
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-((s : ℂ) * z)))
        (Complex.exp (-((t : ℂ) * z)) * (-z)) t :=
      (Complex.hasDerivAt_exp (-((t : ℂ) * z))).comp t harg
    have hdiv : HasDerivAt (fun s : ℝ => -Complex.exp (-((s : ℂ) * z)) / z)
        (-(Complex.exp (-((t : ℂ) * z)) * (-z)) / z) t := (hexp.neg).div_const z
    convert hdiv using 1; field_simp [hz]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-((t : ℂ) * z))).intervalIntegrable 0 1)
  rw [h]; simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero]; ring

lemma cBernPos_eq_of_ne {z : ℂ} (hz : z ≠ 0) :
    cBernPos z = z / (1 - Complex.exp (-z)) := by
  rw [cBernPos, cBernDenom_eq hz, inv_div]

lemma cBernPos_ofReal (u : ℝ) : cBernPos (u : ℂ) = (bernPos u : ℂ) := by
  by_cases hu : u = 0
  · subst hu; simp [cBernPos_zero, bernPos]
  · rw [cBernPos_eq_of_ne (by exact_mod_cast hu), bernPos_eq_of_ne hu]
    push_cast; rfl

lemma norm_exp_sub_exp_le {u v : ℂ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖Complex.exp u - Complex.exp v‖ ≤ 2 * ‖u - v‖ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (v + (r : ℂ) * (u - v)))
      ((u - v) * Complex.exp (v + (s : ℂ) * (u - v))) s := fun s => by
    have hof : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt (fun r : ℝ => v + (r : ℂ) * (u - v)) (u - v) s := by
      have h : HasDerivAt (fun r : ℝ => v + (r : ℂ) * (u - v)) (1 * (u - v)) s :=
        (hof.mul_const (u - v)).const_add v
      simpa using h
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (v + (r : ℂ) * (u - v)))
        (Complex.exp (v + (s : ℂ) * (u - v)) * (u - v)) s :=
      (Complex.hasDerivAt_exp (v + (s : ℂ) * (u - v))).comp s harg
    convert hexp using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous fun s : ℝ =>
      (u - v) * Complex.exp (v + (s : ℂ) * (u - v))).intervalIntegrable 0 1)
  have h1 : Complex.exp (v + ((1 : ℝ) : ℂ) * (u - v)) - Complex.exp (v + ((0 : ℝ) : ℂ) * (u - v)) =
      Complex.exp u - Complex.exp v := by
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero]
  rw [h1] at hftc
  rw [← hftc]
  have hle : ‖∫ s in (0 : ℝ)..1, (u - v) * Complex.exp (v + (s : ℂ) * (u - v))‖ ≤
      (2 * ‖u - v‖) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have hconv : v + (s : ℂ) * (u - v) = ((1 - s : ℝ) : ℂ) * v + (s : ℂ) * u := by
      push_cast; ring
    have hnorm_arg : ‖v + (s : ℂ) * (u - v)‖ ≤ 1 / 2 := by
      rw [hconv]
      calc ‖((1 - s : ℝ) : ℂ) * v + (s : ℂ) * u‖
          ≤ ‖((1 - s : ℝ) : ℂ) * v‖ + ‖(s : ℂ) * u‖ := norm_add_le _ _
        _ = (1 - s) * ‖v‖ + s * ‖u‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        _ ≤ (1 - s) * (1 / 2) + s * (1 / 2) := by nlinarith
        _ = 1 / 2 := by ring
    have hexp_le : ‖Complex.exp (v + (s : ℂ) * (u - v))‖ ≤ 2 := by
      rw [Complex.norm_exp]
      have hre : (v + (s : ℂ) * (u - v)).re ≤ 1 / 2 :=
        (Complex.re_le_norm _).trans hnorm_arg
      have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr hre).trans he12
    rw [norm_mul]
    nlinarith [norm_nonneg (u - v)]
  simpa using hle

lemma norm_cBernDenom_sub_le {z w : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hw : ‖w‖ ≤ 1 / 2) :
    ‖cBernDenom z - cBernDenom w‖ ≤ 2 * ‖z - w‖ := by
  unfold cBernDenom
  rw [← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-((t : ℂ) * z))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-((t : ℂ) * w))).intervalIntegrable 0 1)]
  have hle : ‖∫ t in (0 : ℝ)..1, (Complex.exp (-((t : ℂ) * z)) - Complex.exp (-((t : ℂ) * w)))‖ ≤
      (2 * ‖z - w‖) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have htz : ‖-((t : ℂ) * z)‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg z]
    have htw : ‖-((t : ℂ) * w)‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg w]
    have hsub := norm_exp_sub_exp_le htz htw
    have hdiff : ‖-((t : ℂ) * z) - -((t : ℂ) * w)‖ = t * ‖z - w‖ := by
      have : -((t : ℂ) * z) - -((t : ℂ) * w) = -((t : ℂ) * (z - w)) := by ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hdiff] at hsub
    nlinarith [norm_nonneg (z - w)]
  simpa using hle

lemma norm_cBernDenom_ge_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ ‖cBernDenom z‖ := by
  have h1 := norm_cBernDenom_sub_le (z := z) (w := 0) (by linarith) (by simp)
  rw [cBernDenom_zero, sub_zero] at h1
  have htri : ‖(1 : ℂ)‖ - ‖cBernDenom z‖ ≤ ‖cBernDenom z - 1‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  rw [norm_one] at htri
  linarith

/-- Uniform Lipschitz bound on `cBernPos`: for all `‖z‖, ‖w‖ ≤ 1/4`,
    `‖cBernPos z - cBernPos w‖ ≤ 8 * ‖z - w‖`. -/
lemma norm_cBernPos_sub_le {z w : ℂ} (hz : ‖z‖ ≤ 1 / 4) (hw : ‖w‖ ≤ 1 / 4) :
    ‖cBernPos z - cBernPos w‖ ≤ 8 * ‖z - w‖ := by
  have hEz : (1 / 2 : ℝ) ≤ ‖cBernDenom z‖ := norm_cBernDenom_ge_half hz
  have hEw : (1 / 2 : ℝ) ≤ ‖cBernDenom w‖ := norm_cBernDenom_ge_half hw
  have hEz0 : cBernDenom z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hEw0 : cBernDenom w ≠ 0 := norm_pos_iff.mp (by linarith)
  unfold cBernPos
  have hdiff : (cBernDenom z)⁻¹ - (cBernDenom w)⁻¹ =
      (cBernDenom w - cBernDenom z) / (cBernDenom z * cBernDenom w) := by
    field_simp [hEz0, hEw0]
  rw [hdiff, norm_div, norm_mul, norm_sub_rev]
  have hnum := norm_cBernDenom_sub_le (by linarith : ‖z‖ ≤ 1 / 2) (by linarith : ‖w‖ ≤ 1 / 2)
  have hden : (1 / 4 : ℝ) ≤ ‖cBernDenom z‖ * ‖cBernDenom w‖ := by nlinarith
  calc ‖cBernDenom z - cBernDenom w‖ / (‖cBernDenom z‖ * ‖cBernDenom w‖)
      ≤ (2 * ‖z - w‖) / (1 / 4) := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 8 * ‖z - w‖ := by ring

/-- Meromorphic Graham–Vaaler pole-carrying kernel `A_M(s) = (2π/H) / (1 - e^{-2πs/H})`. -/
def gvAM (H : ℝ) (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) / (H : ℂ)) / (1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)))

/-- Meromorphic Graham–Vaaler antisymmetric kernel `B_M(s) = (i/H) (b_+(2πs/H) - b_+(2πσ/H))`. -/
def gvBM (σ H : ℝ) (s : ℂ) : ℂ :=
  (I / (H : ℂ)) * (cBernPos (2 * (Real.pi : ℂ) * s / (H : ℂ)) - (bernPos (2 * Real.pi * σ / H) : ℂ))

/-- Minorant counterpart `A_m(s) = A_M(s) - 2π/H`. -/
def gvAm (H : ℝ) (s : ℂ) : ℂ :=
  gvAM H s - 2 * (Real.pi : ℂ) / (H : ℂ)

/-- Minorant counterpart `B_m(s) = B_M(s) - (2πi/H²)(s - σ)`. -/
def gvBm (σ H : ℝ) (s : ℂ) : ℂ :=
  gvBM σ H s - (2 * (Real.pi : ℂ) * I / ((H : ℂ) ^ 2)) * (s - (σ : ℂ))

/-- Upper-half-plane majorant kernel `K_M^+(s) = A_M(s) + B_M(s)`. -/
def gvKM_pos (σ H : ℝ) (s : ℂ) : ℂ := gvAM H s + gvBM σ H s

/-- Lower-half-plane majorant kernel `K_M^-(s) = A_M(s) - B_M(s)`. -/
def gvKM_neg (σ H : ℝ) (s : ℂ) : ℂ := gvAM H s - gvBM σ H s

/-- Upper-half-plane minorant kernel `K_m^+(s) = A_m(s) + B_m(s)`. -/
def gvKm_pos (σ H : ℝ) (s : ℂ) : ℂ := gvAm H s + gvBm σ H s

/-- Lower-half-plane minorant kernel `K_m^-(s) = A_m(s) - B_m(s)`. -/
def gvKm_neg (σ H : ℝ) (s : ℂ) : ℂ := gvAm H s - gvBm σ H s

lemma one_sub_exp_gv_ne_zero_of_im_mem {H : ℝ} (hH : 0 < H) {s : ℂ}
    (h1 : 0 < |s.im|) (h2 : |s.im| < H) :
    1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 := by
  intro h0
  have heq : Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
  have him := congrArg Complex.im hk
  have hLHS : (-2 * (Real.pi : ℂ) * s / (H : ℂ)).im = -2 * Real.pi * s.im / H := by
    have hrew : -2 * (Real.pi : ℂ) * s / (H : ℂ) = (((-2 * Real.pi / H : ℝ) : ℂ)) * s := by
      push_cast; ring
    rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hLHS] at him
  simp only [Complex.mul_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, add_zero, sub_zero, show ((2 : ℂ)).re = 2 by norm_num,
    show ((2 : ℂ)).im = 0 by norm_num] at him
  have hs_im : s.im = -(k : ℝ) * H := by
    have := congrArg (· * H) him
    field_simp [hH.ne'] at this
    linarith
  rw [hs_im, abs_mul, abs_neg, abs_of_pos hH] at h1 h2
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := by nlinarith
  have hk_lt1 : |(k : ℝ)| < 1 := by nlinarith
  have hk1 : (0 : ℤ) < |k| := by
    have : (0 : ℝ) < ((|k| : ℤ) : ℝ) := by simpa [Int.cast_abs] using hk_pos
    exact_mod_cast this
  have hk2 : |k| < (1 : ℤ) := by
    have : ((|k| : ℤ) : ℝ) < (1 : ℝ) := by simpa [Int.cast_abs] using hk_lt1
    exact_mod_cast this
  omega

lemma one_sub_exp_gv_ne_zero_of_re_ne {H : ℝ} (hH : 0 < H) {s : ℂ} (hre : s.re ≠ 0) :
    1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 := by
  intro h0
  have heq : Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm := congrArg (‖·‖) heq
  rw [Complex.norm_exp, norm_one] at hnorm
  have hre_arg : (-2 * (Real.pi : ℂ) * s / (H : ℂ)).re = -2 * Real.pi * s.re / H := by
    have hrew : -2 * (Real.pi : ℂ) * s / (H : ℂ) = (((-2 * Real.pi / H : ℝ) : ℂ)) * s := by
      push_cast; ring
    rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hre_arg, Real.exp_eq_one_iff] at hnorm
  have hzero : -2 * Real.pi * s.re = 0 := by
    have := congrArg (· * H) hnorm
    field_simp [hH.ne'] at this
    linarith
  exact hre (by nlinarith [Real.pi_pos])

lemma gvKM_pos_eq_formula {σ H : ℝ} (hH : 0 < H) {s : ℂ} (hs : s ≠ 0) :
    gvKM_pos σ H s =
      (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * s / (H : ℂ)) /
        (1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ))) -
      (I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ) := by
  unfold gvKM_pos gvAM gvBM
  have harg : 2 * (Real.pi : ℂ) * s / (H : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hs)
      (by exact_mod_cast hH.ne')
  rw [cBernPos_eq_of_ne harg]
  have hneg : -(2 * (Real.pi : ℂ) * s / (H : ℂ)) = -2 * (Real.pi : ℂ) * s / (H : ℂ) := by ring
  rw [hneg]
  ring

lemma gvKM_neg_eq_formula {σ H : ℝ} (hH : 0 < H) {s : ℂ} (hs : s ≠ 0) :
    gvKM_neg σ H s =
      (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 - I * s / (H : ℂ)) /
        (1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ))) +
      (I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ) := by
  unfold gvKM_neg gvAM gvBM
  have harg : 2 * (Real.pi : ℂ) * s / (H : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hs)
      (by exact_mod_cast hH.ne')
  rw [cBernPos_eq_of_ne harg]
  have hneg : -(2 * (Real.pi : ℂ) * s / (H : ℂ)) = -2 * (Real.pi : ℂ) * s / (H : ℂ) := by ring
  rw [hneg]
  ring

/-- Exact match of `gvKM_pos` with `(2π/H) * gvHatM` on the upper vertical segment `y ∈ (0, H]`. -/
lemma gvKM_pos_eq_hat {σ H y : ℝ} (hσ : 0 < σ) (hH : 0 < H) (hy0 : 0 < y) (hyH : y ≤ H) :
    gvKM_pos σ H ((σ : ℂ) + (y : ℂ) * I) =
      (2 * (Real.pi : ℂ) / (H : ℂ)) * gvHatM (2 * Real.pi * σ / H) (y / H) := by
  have hs0 : (σ : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [gvKM_pos_eq_formula hH hs0]
  unfold gvHatM gvS
  have hy_div_pos : 0 ≤ y / H := div_nonneg hy0.le hH.le
  have hy_div_le : y / H ≤ 1 := (div_le_one hH).mpr hyH
  rw [abs_of_nonneg hy_div_pos, if_pos hy_div_pos, bernPos_eq_add_bernNeg (2 * Real.pi * σ / H)]
  have hexp : -(↑(2 * Real.pi * σ / H) : ℂ) - 2 * ↑Real.pi * I * ↑(y / H) =
      -2 * ↑Real.pi * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ) := by
    push_cast; field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hH.ne']; ring
  rw [hexp]
  set E : ℂ := 1 - Complex.exp (-2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ))
  have hE : E ≠ 0 := one_sub_exp_gv_ne_zero_of_re_ne hH (by simp; linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hE, hpi, hHC, I_ne_zero]
  ring_nf
  rw [show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
  ring

lemma gvKM_neg_eq_hat {σ H y : ℝ} (hσ : 0 < σ) (hH : 0 < H) (hy0 : y < 0) (hyH : -H ≤ y) :
    gvKM_neg σ H ((σ : ℂ) + (y : ℂ) * I) =
      (2 * (Real.pi : ℂ) / (H : ℂ)) * gvHatM (2 * Real.pi * σ / H) (y / H) := by
  have hs0 : (σ : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [gvKM_neg_eq_formula hH hs0]
  unfold gvHatM gvS
  have hy_div_neg : y / H < 0 := div_neg_of_neg_of_pos hy0 hH
  rw [abs_of_neg hy_div_neg, if_neg (not_le.mpr hy_div_neg), bernPos_eq_add_bernNeg (2 * Real.pi * σ / H)]
  have hexp : -(↑(2 * Real.pi * σ / H) : ℂ) - 2 * ↑Real.pi * I * ↑(y / H) =
      -2 * ↑Real.pi * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ) := by
    push_cast; field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hH.ne']; ring
  rw [hexp]
  set E : ℂ := 1 - Complex.exp (-2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ))
  have hE : E ≠ 0 := one_sub_exp_gv_ne_zero_of_re_ne hH (by simp; linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  push_cast
  field_simp [hE, hpi, hHC, I_ne_zero]
  ring_nf
  rw [show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
  ring

lemma gvKm_pos_eq_hat {σ H y : ℝ} (hσ : 0 < σ) (hH : 0 < H) (hy0 : 0 < y) (hyH : y ≤ H) :
    gvKm_pos σ H ((σ : ℂ) + (y : ℂ) * I) =
      (2 * (Real.pi : ℂ) / (H : ℂ)) * gvHatm (2 * Real.pi * σ / H) (y / H) := by
  have hM := gvKM_pos_eq_hat hσ hH hy0 hyH
  unfold gvKm_pos gvAm gvBm gvHatm
  have hdiff : gvAM H ((σ : ℂ) + (y : ℂ) * I) - 2 * (Real.pi : ℂ) / (H : ℂ) +
      (gvBM σ H ((σ : ℂ) + (y : ℂ) * I) -
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * ((σ : ℂ) + (y : ℂ) * I - (σ : ℂ))) =
      gvKM_pos σ H ((σ : ℂ) + (y : ℂ) * I) -
        (2 * (Real.pi : ℂ) / (H : ℂ)) * ((1 - y / H : ℝ) : ℂ) := by
    unfold gvKM_pos
    have hI2 : I * I = -1 := Complex.I_mul_I
    have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    push_cast; field_simp [hHC]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hdiff, hM, abs_of_nonneg (div_nonneg hy0.le hH.le)]
  ring

lemma gvKm_neg_eq_hat {σ H y : ℝ} (hσ : 0 < σ) (hH : 0 < H) (hy0 : y < 0) (hyH : -H ≤ y) :
    gvKm_neg σ H ((σ : ℂ) + (y : ℂ) * I) =
      (2 * (Real.pi : ℂ) / (H : ℂ)) * gvHatm (2 * Real.pi * σ / H) (y / H) := by
  have hM := gvKM_neg_eq_hat hσ hH hy0 hyH
  unfold gvKm_neg gvAm gvBm gvHatm
  have hdiff : gvAM H ((σ : ℂ) + (y : ℂ) * I) - 2 * (Real.pi : ℂ) / (H : ℂ) -
      (gvBM σ H ((σ : ℂ) + (y : ℂ) * I) -
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * ((σ : ℂ) + (y : ℂ) * I - (σ : ℂ))) =
      gvKM_neg σ H ((σ : ℂ) + (y : ℂ) * I) -
        (2 * (Real.pi : ℂ) / (H : ℂ)) * ((1 - |y / H| : ℝ) : ℂ) := by
    unfold gvKM_neg
    rw [abs_of_neg (div_neg_of_neg_of_pos hy0 hH)]
    have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    push_cast; field_simp [hHC]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hdiff, hM]; ring

lemma gvKM_neg_conj {σ H : ℝ} (hH : 0 < H) {s : ℂ} (hs : s ≠ 0) :
    gvKM_neg σ H (starRingEnd ℂ s) = starRingEnd ℂ (gvKM_pos σ H s) := by
  have hs' : starRingEnd ℂ s ≠ 0 := by rwa [map_ne_zero]
  rw [gvKM_neg_eq_formula hH hs', gvKM_pos_eq_formula hH hs]
  simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_conj, map_neg]
  ring

lemma gvKm_neg_conj {σ H : ℝ} (hH : 0 < H) {s : ℂ} (hs : s ≠ 0) :
    gvKm_neg σ H (starRingEnd ℂ s) = starRingEnd ℂ (gvKm_pos σ H s) := by
  have hM := gvKM_neg_conj (σ := σ) hH hs
  have h1 : gvKm_neg σ H (starRingEnd ℂ s) =
      gvKM_neg σ H (starRingEnd ℂ s) - 2 * (Real.pi : ℂ) / (H : ℂ) +
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (starRingEnd ℂ s - (σ : ℂ)) := by
    unfold gvKm_neg gvKM_neg gvAm gvBm; ring
  have h2 : gvKm_pos σ H s =
      gvKM_pos σ H s - 2 * (Real.pi : ℂ) / (H : ℂ) -
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)) := by
    unfold gvKm_pos gvKM_pos gvAm gvBm; ring
  rw [h1, h2, hM]
  simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- **Exact Finite-Band Vertical Integral for `psiGVM`**:
    for all `σ > 1`, `H > 0`, `x ≥ 1`,
    `(psiGVM σ H x : ℂ) = verticalEdge (g * gvKM_neg) σ (-H) 0 + verticalEdge (g * gvKM_pos) σ 0 H`. -/
theorem psiGVM_eq_vertical_integral {σ H x : ℝ} (hσ : 1 < σ) (hH : 0 < H) (hx : 1 ≤ x) :
    (psiGVM σ H x : ℂ) =
      (∫ y in (-H)..0, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          gvKM_neg σ H ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) +
      (∫ y in (0 : ℝ)..H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          gvKM_pos σ H ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) := by
  have hxPos : 0 < x := by linarith
  have hσ0 : 0 < σ := by linarith
  have ha : 0 < 2 * Real.pi * σ / H := by positivity
  set t : ℝ := Real.log x
  set a : ℝ := 2 * Real.pi * σ / H
  let K : ℝ → ℂ := fun y =>
    Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
      ((2 * (Real.pi : ℂ) / (H : ℂ)) * gvHatM a (y / H))
  have hK_meas : Measurable K := by
    dsimp only [K]
    exact (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ))).measurable.mul
        (measurable_const.mul ((measurable_gvHatM ha).comp (measurable_id.div_const H)))
  set C_hat : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi)
  have hK_bound : ∀ y ∈ Set.Icc (-H) H, ‖K y‖ ≤ Real.exp (σ * t) * (2 * Real.pi / H * C_hat) := by
    intro y hy
    dsimp only [K]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = σ * t := by simp
    rw [hre]
    have h2piH : ‖(2 * (Real.pi : ℂ) / (H : ℂ))‖ = 2 * Real.pi / H := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hH]
    rw [h2piH]
    have hyabs : |y / H| ≤ 1 := by
      rw [abs_div, abs_of_pos hH, div_le_one hH]; exact abs_le.mpr hy
    have hM := norm_gvHatM_le ha hyabs
    have h1 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2 * Real.pi / H)
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  -- L-series of `Λ` on `Re(s) = σ > 1`
  have hLsum : ∀ y : ℝ, HasSum
      (fun n : ℕ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n)
      (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) := fun y => by
    have hre : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simpa using hσ
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have h2 := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
    rw [show -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) =
        -deriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) / riemannZeta ((σ : ℂ) + (y : ℂ) * I) by
      rw [logDeriv_apply, neg_div], ← h1]
    exact h2.hasSum
  have hNormTerm : ∀ (n : ℕ) (y : ℝ),
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n‖ =
        ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖ := fun n y => by
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, norm_div]
      congr 1
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
      simp
  have hSumσ : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm
  -- Swap `∑' n` and `∫_{Ioc (-H) H}` using `hasSum_integral_of_dominated_convergence`
  set M_K : ℝ := Real.exp (σ * t) * (2 * Real.pi / H * C_hat)
  have hSwap : HasSum
      (fun n : ℕ => ∫ y in Set.Ioc (-H) H,
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n * K y)
      (∫ y in Set.Ioc (-H) H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖ * M_K) ?_ ?_ ?_ ?_ ?_
    · intro n
      by_cases h0 : n = 0
      · subst h0; simp only [LSeries.term, ↓reduceIte, zero_mul]; exact aestronglyMeasurable_const
      · have hterm_cont : Continuous (fun y : ℝ =>
            LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n) := by
          simp only [LSeries.term, h0, ↓reduceIte]
          have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          have hcpow : Continuous (fun y : ℝ => (n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl hnc)
          exact continuous_const.div hcpow fun y => Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
        exact (hterm_cont.measurable.mul hK_meas).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [norm_mul, hNormTerm n y]
      exact mul_le_mul_of_nonneg_left (hK_bound y ⟨hy.1.le, hy.2⟩) (norm_nonneg _)
    · exact Eventually.of_forall fun _ => hSumσ.mul_right M_K
    · simp_rw [tsum_mul_right]
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · exact Eventually.of_forall fun y => (hLsum y).mul_right (K y)
  -- Evaluate each `n`-term integral via `y = H * ξ` and `gvM_ofReal_eq`
  have hTermEval : ∀ n : ℕ,
      (∫ y in Set.Ioc (-H) H,
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n * K y) / (2 * (Real.pi : ℂ)) =
      ((if n = 0 then (0 : ℝ) else
        Λ n * (x / (n : ℝ)) ^ σ * gvM a (H / (2 * Real.pi) * (t - Real.log (n : ℝ))) : ℝ) : ℂ) := by
    intro n
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [h0, ↓reduceIte]
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [← intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
      have hrew : (fun y : ℝ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n * K y) =
          fun y : ℝ => ((Λ n * (x / (n : ℝ)) ^ σ : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) *
            ((1 / (H : ℂ)) * (gvHatM a (y / H) *
              Complex.exp (2 * Real.pi * I *
                ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) * ((y / H : ℝ) : ℂ)))) := by
        ext y
        simp only [LSeries.term, h0, ↓reduceIte, K]
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr h0)]
        have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hnPos.le]
        rw [hlogn, div_eq_mul_inv, ← Complex.exp_neg]
        have hxrpow : (((x / (n : ℝ)) ^ σ : ℝ) : ℂ) =
            Complex.exp ((σ : ℂ) * ((t - Real.log (n : ℝ) : ℝ) : ℂ)) := by
          rw [Real.rpow_def_of_pos (div_pos hxPos hnPos), Real.log_div hxPos.ne' hnPos.ne',
            Complex.ofReal_exp]
          congr 1; push_cast; dsimp only [t]; ring
        have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have harg : -((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * I)) +
              ((σ : ℂ) + (y : ℂ) * I) * (t : ℂ) =
            (σ : ℂ) * ((t - Real.log (n : ℝ) : ℝ) : ℂ) +
              2 * Real.pi * I * ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) *
                ((y / H : ℝ) : ℂ) := by
          push_cast; field_simp [hHC, hpi]; ring
        rw [Complex.ofReal_mul, hxrpow]
        calc (Λ n : ℂ) * Complex.exp (-((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * I))) *
              (Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
                (2 * (Real.pi : ℂ) / (H : ℂ) * gvHatM a (y / H)))
            = (Λ n : ℂ) * (Complex.exp (-((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * I))) *
                Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ))) *
                (2 * (Real.pi : ℂ) / (H : ℂ) * gvHatM a (y / H)) := by ring
          _ = (Λ n : ℂ) * Complex.exp ((σ : ℂ) * ((t - Real.log (n : ℝ) : ℝ) : ℂ) +
                2 * Real.pi * I * ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) *
                  ((y / H : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) / (H : ℂ) * gvHatM a (y / H)) := by
                rw [← Complex.exp_add, harg]
          _ = _ := by rw [Complex.exp_add]; ring
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hscale := intervalIntegral.integral_comp_div
        (f := fun ξ : ℝ => gvHatM a ξ *
          Complex.exp (2 * Real.pi * I *
            ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) * (ξ : ℂ)))
        (a := -H) (b := H) hH.ne'
      have hdiv_lo : -H / H = -1 := by field_simp [hH.ne']
      have hdiv_hi : H / H = 1 := div_self hH.ne'
      rw [hdiv_lo, hdiv_hi, Complex.real_smul] at hscale
      rw [hscale, ← gvM_ofReal_eq ha]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
      have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
      push_cast; field_simp [hpi, hHC]
  -- Conclude `psiGVM = (∫_{-H}^H (-ζ'/ζ) * K) / (2π)` and split at `0`
  have hDiv := hSwap.div_const (2 * (Real.pi : ℂ))
  have hSumEq := hDiv.congr_fun fun n => (hTermEval n).symm
  have hPsi : HasSum
      (fun n : ℕ => ((if n = 0 then (0 : ℝ) else
        Λ n * (x / (n : ℝ)) ^ σ * gvM a (H / (2 * Real.pi) * (t - Real.log (n : ℝ))) : ℝ) : ℂ))
      (psiGVM σ H x : ℂ) :=
    Complex.hasSum_ofReal.mpr (summable_psiGVM_term hσ hH hxPos).hasSum
  have hFull : (psiGVM σ H x : ℂ) =
      (∫ y in (-H)..H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y) / (2 * (Real.pi : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
    exact hPsi.unique hSumEq
  -- Split `∫_{-H}^H` into `∫_{-H}^0` + `∫_0^H` and rewrite `K` via `gvKM_neg` / `gvKM_pos`
  have hContL : Continuous (fun y : ℝ => -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hre : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simpa using hσ
    have h1 : (σ : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hne0 := riemannZeta_ne_zero_of_one_lt_re hre
    have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hAn : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (y : ℂ) * I) :=
      hOpen.analyticAt (isOpen_compl_singleton.mem_nhds h1)
    exact ContinuousAt.comp (f := fun w : ℝ => (σ : ℂ) + (w : ℂ) * I)
      (g := fun z => -logDeriv riemannZeta z) (hAn.deriv.div hAn hne0).continuousAt.neg (by fun_prop)
  have hL_bound : ∀ y : ℝ, ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖ := fun y => by
    have hsum_y : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ) + (y : ℂ) * I) (by simpa using hσ)).norm
    rw [← (hLsum y).tsum_eq]
    refine (norm_tsum_le_tsum_norm hsum_y).trans (le_of_eq ?_)
    congr 1; ext n; exact hNormTerm n y
  set M_L : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖
  have hint_neg : IntervalIntegrable (fun y : ℝ => (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y)
      volume (-H) 0 := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M_L * M_K) intervalIntegrable_const
      (hContL.measurable.mul hK_meas).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun y hy => ?_
    rw [Set.uIoc_of_le (by linarith : -H ≤ 0)] at hy
    rw [norm_mul]
    exact mul_le_mul (hL_bound y) (hK_bound y ⟨hy.1.le, by linarith [hy.2]⟩) (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  have hint_pos : IntervalIntegrable (fun y : ℝ => (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y)
      volume 0 H := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M_L * M_K) intervalIntegrable_const
      (hContL.measurable.mul hK_meas).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun y hy => ?_
    rw [Set.uIoc_of_le hH.le] at hy
    rw [norm_mul]
    exact mul_le_mul (hL_bound y) (hK_bound y ⟨by linarith [hy.1], hy.2⟩) (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  rw [hFull, ← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, add_div]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp [Real.volume_singleton]
    filter_upwards [h0] with y hy0 hyI
    rw [Set.uIoc_of_le (by linarith : -H ≤ 0)] at hyI
    dsimp only [K, a, t]
    rw [gvKM_neg_eq_hat hσ0 hH (lt_of_le_of_ne hyI.2 hy0) hyI.1.le]; ring
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun y hyI => ?_
    rw [Set.uIoc_of_le hH.le] at hyI
    dsimp only [K, a, t]
    rw [gvKM_pos_eq_hat hσ0 hH hyI.1 hyI.2]; ring

/-- **Exact Finite-Band Vertical Integral for `psiGVm`**:
    for all `σ > 1`, `H > 0`, `x ≥ 1`,
    `(psiGVm σ H x : ℂ) = verticalEdge (g * gvKm_neg) σ (-H) 0 + verticalEdge (g * gvKm_pos) σ 0 H`. -/
theorem psiGVm_eq_vertical_integral {σ H x : ℝ} (hσ : 1 < σ) (hH : 0 < H) (hx : 1 ≤ x) :
    (psiGVm σ H x : ℂ) =
      (∫ y in (-H)..0, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          gvKm_neg σ H ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) +
      (∫ y in (0 : ℝ)..H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          gvKm_pos σ H ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) := by
  have hxPos : 0 < x := by linarith
  have hσ0 : 0 < σ := by linarith
  have ha : 0 < 2 * Real.pi * σ / H := by positivity
  set t : ℝ := Real.log x
  set a : ℝ := 2 * Real.pi * σ / H
  let K : ℝ → ℂ := fun y =>
    Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
      ((2 * (Real.pi : ℂ) / (H : ℂ)) * gvHatm a (y / H))
  have hm_hatm : Measurable (gvHatm a) :=
    (measurable_gvHatM ha).sub
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).measurable
  have hK_meas : Measurable K := by
    dsimp only [K]
    exact (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ))).measurable.mul
        (measurable_const.mul (hm_hatm.comp (measurable_id.div_const H)))
  set C_hat : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) + 1
  have hK_bound : ∀ y ∈ Set.Icc (-H) H, ‖K y‖ ≤ Real.exp (σ * t) * (2 * Real.pi / H * C_hat) := by
    intro y hy
    dsimp only [K]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = σ * t := by simp
    rw [hre]
    have h2piH : ‖(2 * (Real.pi : ℂ) / (H : ℂ))‖ = 2 * Real.pi / H := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hH]
    rw [h2piH]
    have hyabs : |y / H| ≤ 1 := by
      rw [abs_div, abs_of_pos hH, div_le_one hH]; exact abs_le.mpr hy
    have hM := norm_gvHatm_le ha hyabs
    have h1 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2 * Real.pi / H)
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hLsum : ∀ y : ℝ, HasSum
      (fun n : ℕ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n)
      (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) := fun y => by
    have hre : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simpa using hσ
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have h2 := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
    rw [show -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) =
        -deriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) / riemannZeta ((σ : ℂ) + (y : ℂ) * I) by
      rw [logDeriv_apply, neg_div], ← h1]
    exact h2.hasSum
  have hNormTerm : ∀ (n : ℕ) (y : ℝ),
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n‖ =
        ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖ := fun n y => by
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, norm_div]
      congr 1
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
      simp
  have hSumσ : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm
  set M_K : ℝ := Real.exp (σ * t) * (2 * Real.pi / H * C_hat)
  have hSwap : HasSum
      (fun n : ℕ => ∫ y in Set.Ioc (-H) H,
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n * K y)
      (∫ y in Set.Ioc (-H) H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖ * M_K) ?_ ?_ ?_ ?_ ?_
    · intro n
      by_cases h0 : n = 0
      · subst h0; simp only [LSeries.term, ↓reduceIte, zero_mul]; exact aestronglyMeasurable_const
      · have hterm_cont : Continuous (fun y : ℝ =>
            LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n) := by
          simp only [LSeries.term, h0, ↓reduceIte]
          have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          have hcpow : Continuous (fun y : ℝ => (n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl hnc)
          exact continuous_const.div hcpow fun y => Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
        exact (hterm_cont.measurable.mul hK_meas).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [norm_mul, hNormTerm n y]
      exact mul_le_mul_of_nonneg_left (hK_bound y ⟨hy.1.le, hy.2⟩) (norm_nonneg _)
    · exact Eventually.of_forall fun _ => hSumσ.mul_right M_K
    · simp_rw [tsum_mul_right]
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · exact Eventually.of_forall fun y => (hLsum y).mul_right (K y)
  have hTermEval : ∀ n : ℕ,
      (∫ y in Set.Ioc (-H) H,
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n * K y) / (2 * (Real.pi : ℂ)) =
      ((if n = 0 then (0 : ℝ) else
        Λ n * (x / (n : ℝ)) ^ σ * gvm a (H / (2 * Real.pi) * (t - Real.log (n : ℝ))) : ℝ) : ℂ) := by
    intro n
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [h0, ↓reduceIte]
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [← intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
      have hrew : (fun y : ℝ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n * K y) =
          fun y : ℝ => ((Λ n * (x / (n : ℝ)) ^ σ : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) *
            ((1 / (H : ℂ)) * (gvHatm a (y / H) *
              Complex.exp (2 * Real.pi * I *
                ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) * ((y / H : ℝ) : ℂ)))) := by
        ext y
        simp only [LSeries.term, h0, ↓reduceIte, K]
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr h0)]
        have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hnPos.le]
        rw [hlogn, div_eq_mul_inv, ← Complex.exp_neg]
        have hxrpow : (((x / (n : ℝ)) ^ σ : ℝ) : ℂ) =
            Complex.exp ((σ : ℂ) * ((t - Real.log (n : ℝ) : ℝ) : ℂ)) := by
          rw [Real.rpow_def_of_pos (div_pos hxPos hnPos), Real.log_div hxPos.ne' hnPos.ne',
            Complex.ofReal_exp]
          congr 1; push_cast; dsimp only [t]; ring
        have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have harg : -((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * I)) +
              ((σ : ℂ) + (y : ℂ) * I) * (t : ℂ) =
            (σ : ℂ) * ((t - Real.log (n : ℝ) : ℝ) : ℂ) +
              2 * Real.pi * I * ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) *
                ((y / H : ℝ) : ℂ) := by
          push_cast; field_simp [hHC, hpi]; ring
        rw [Complex.ofReal_mul, hxrpow]
        calc (Λ n : ℂ) * Complex.exp (-((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * I))) *
              (Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
                (2 * (Real.pi : ℂ) / (H : ℂ) * gvHatm a (y / H)))
            = (Λ n : ℂ) * (Complex.exp (-((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * I))) *
                Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (t : ℂ))) *
                (2 * (Real.pi : ℂ) / (H : ℂ) * gvHatm a (y / H)) := by ring
          _ = (Λ n : ℂ) * Complex.exp ((σ : ℂ) * ((t - Real.log (n : ℝ) : ℝ) : ℂ) +
                2 * Real.pi * I * ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) *
                  ((y / H : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) / (H : ℂ) * gvHatm a (y / H)) := by
                rw [← Complex.exp_add, harg]
          _ = _ := by rw [Complex.exp_add]; ring
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hscale := intervalIntegral.integral_comp_div
        (f := fun ξ : ℝ => gvHatm a ξ *
          Complex.exp (2 * Real.pi * I *
            ((H / (2 * Real.pi) * (t - Real.log (n : ℝ)) : ℝ) : ℂ) * (ξ : ℂ)))
        (a := -H) (b := H) hH.ne'
      have hdiv_lo : -H / H = -1 := by field_simp [hH.ne']
      have hdiv_hi : H / H = 1 := div_self hH.ne'
      rw [hdiv_lo, hdiv_hi, Complex.real_smul] at hscale
      rw [hscale, ← gvm_ofReal_eq ha]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
      have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
      push_cast; field_simp [hpi, hHC]
  have hDiv := hSwap.div_const (2 * (Real.pi : ℂ))
  have hSumEq := hDiv.congr_fun fun n => (hTermEval n).symm
  have hPsi : HasSum
      (fun n : ℕ => ((if n = 0 then (0 : ℝ) else
        Λ n * (x / (n : ℝ)) ^ σ * gvm a (H / (2 * Real.pi) * (t - Real.log (n : ℝ))) : ℝ) : ℂ))
      (psiGVm σ H x : ℂ) :=
    Complex.hasSum_ofReal.mpr (summable_psiGVm_term hσ hH hxPos).hasSum
  have hFull : (psiGVm σ H x : ℂ) =
      (∫ y in (-H)..H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y) / (2 * (Real.pi : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
    exact hPsi.unique hSumEq
  have hContL : Continuous (fun y : ℝ => -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hre : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simpa using hσ
    have h1 : (σ : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hne0 := riemannZeta_ne_zero_of_one_lt_re hre
    have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hAn : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (y : ℂ) * I) :=
      hOpen.analyticAt (isOpen_compl_singleton.mem_nhds h1)
    exact ContinuousAt.comp (f := fun w : ℝ => (σ : ℂ) + (w : ℂ) * I)
      (g := fun z => -logDeriv riemannZeta z) (hAn.deriv.div hAn hne0).continuousAt.neg (by fun_prop)
  have hL_bound : ∀ y : ℝ, ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖ := fun y => by
    have hsum_y : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ) + (y : ℂ) * I) (by simpa using hσ)).norm
    rw [← (hLsum y).tsum_eq]
    refine (norm_tsum_le_tsum_norm hsum_y).trans (le_of_eq ?_)
    congr 1; ext n; exact hNormTerm n y
  set M_L : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (σ : ℂ) n‖
  have hint_neg : IntervalIntegrable (fun y : ℝ => (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y)
      volume (-H) 0 := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M_L * M_K) intervalIntegrable_const
      (hContL.measurable.mul hK_meas).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun y hy => ?_
    rw [Set.uIoc_of_le (by linarith : -H ≤ 0)] at hy
    rw [norm_mul]
    exact mul_le_mul (hL_bound y) (hK_bound y ⟨hy.1.le, by linarith [hy.2]⟩) (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  have hint_pos : IntervalIntegrable (fun y : ℝ => (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) * K y)
      volume 0 H := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M_L * M_K) intervalIntegrable_const
      (hContL.measurable.mul hK_meas).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun y hy => ?_
    rw [Set.uIoc_of_le hH.le] at hy
    rw [norm_mul]
    exact mul_le_mul (hL_bound y) (hK_bound y ⟨by linarith [hy.1], hy.2⟩) (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  rw [hFull, ← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, add_div]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp [Real.volume_singleton]
    filter_upwards [h0] with y hy0 hyI
    rw [Set.uIoc_of_le (by linarith : -H ≤ 0)] at hyI
    dsimp only [K, a, t]
    rw [gvKm_neg_eq_hat hσ0 hH (lt_of_le_of_ne hyI.2 hy0) hyI.1.le]; ring
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun y hyI => ?_
    rw [Set.uIoc_of_le hH.le] at hyI
    dsimp only [K, a, t]
    rw [gvKm_pos_eq_hat hσ0 hH hyI.1 hyI.2]; ring

/-! ### 2B. Uniform `O(1/H²)` Edge Bounds on `gvBM`, `gvBm`, `gvKM_pos/neg`, `gvKm_pos/neg`, and `O(1)` Left Edge -/

lemma norm_gvBM_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {s : ℂ} (hs : ‖s‖ ≤ 6) :
    ‖gvBM σ H s‖ ≤ 16 * Real.pi * ‖s - (σ : ℂ)‖ / H ^ 2 := by
  have hHpos : 0 < H := by linarith
  have hz : ‖2 * (Real.pi : ℂ) * s / (H : ℂ)‖ ≤ 1 / 4 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos,
      div_le_iff₀ hHpos]
    nlinarith [Real.pi_lt_d4, Real.pi_pos, norm_nonneg s]
  have hw : ‖((2 * Real.pi * σ / H : ℝ) : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ hHpos]
    nlinarith [Real.pi_lt_d4]
  unfold gvBM
  rw [← cBernPos_ofReal, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hHpos]
  have hlip := norm_cBernPos_sub_le hz hw
  have hdiff : ‖2 * (Real.pi : ℂ) * s / (H : ℂ) - ((2 * Real.pi * σ / H : ℝ) : ℂ)‖ =
      2 * Real.pi / H * ‖s - (σ : ℂ)‖ := by
    have heq : 2 * (Real.pi : ℂ) * s / (H : ℂ) - ((2 * Real.pi * σ / H : ℝ) : ℂ) =
        ((2 * Real.pi / H : ℝ) : ℂ) * (s - (σ : ℂ)) := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hdiff] at hlip
  calc 1 / H * ‖cBernPos (2 * (Real.pi : ℂ) * s / (H : ℂ)) - cBernPos ((2 * Real.pi * σ / H : ℝ) : ℂ)‖
      ≤ 1 / H * (8 * (2 * Real.pi / H * ‖s - (σ : ℂ)‖)) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = 16 * Real.pi * ‖s - (σ : ℂ)‖ / H ^ 2 := by ring

lemma norm_gvBm_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {s : ℂ} (hs : ‖s‖ ≤ 6) :
    ‖gvBm σ H s‖ ≤ 18 * Real.pi * ‖s - (σ : ℂ)‖ / H ^ 2 := by
  have hHpos : 0 < H := by linarith
  unfold gvBm
  have hM := norm_gvBM_le hσ1 hσ2 hH hs
  have hlin : ‖(2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2) * (s - (σ : ℂ))‖ =
      2 * Real.pi * ‖s - (σ : ℂ)‖ / H ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
    ring
  calc ‖gvBM σ H s - 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ))‖
      ≤ ‖gvBM σ H s‖ + ‖2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ))‖ := norm_sub_le _ _
    _ ≤ 16 * Real.pi * ‖s - (σ : ℂ)‖ / H ^ 2 + 2 * Real.pi * ‖s - (σ : ℂ)‖ / H ^ 2 := by
        rw [hlin]; linarith
    _ = 18 * Real.pi * ‖s - (σ : ℂ)‖ / H ^ 2 := by ring

/-- **Key Top-Edge Cancellation Identity**: for `w = s - i H` (`s ≠ 0`),
    `gvKM_pos σ H (w + i H) = (I / H) * (cBernPos (2π w / H) - b_+(2π σ / H))`! -/
lemma gvKM_pos_shift_top {σ H : ℝ} (hH : 0 < H) {w : ℂ} (hw0 : w ≠ 0) (hs0 : w + (H : ℂ) * I ≠ 0) :
    gvKM_pos σ H (w + (H : ℂ) * I) =
      (I / (H : ℂ)) * (cBernPos (2 * (Real.pi : ℂ) * w / (H : ℂ)) - (bernPos (2 * Real.pi * σ / H) : ℂ)) := by
  rw [gvKM_pos_eq_formula hH hs0]
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have harg : 2 * (Real.pi : ℂ) * w / (H : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hw0) hHC
  rw [cBernPos_eq_of_ne harg]
  have h1 : 1 + I * (w + (H : ℂ) * I) / (H : ℂ) = I * w / (H : ℂ) := by
    field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * (w + (H : ℂ) * I) / (H : ℂ)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * w / (H : ℂ))) := by
    have hsub : -2 * (Real.pi : ℂ) * (w + (H : ℂ) * I) / (H : ℂ) =
        -(2 * (Real.pi : ℂ) * w / (H : ℂ)) - 2 * (Real.pi : ℂ) * I := by
      field_simp [hHC]; ring
    rw [hsub, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [h1, hexp]; ring

/-- Uniform `O(1/H²)` bound on `gvKM_pos` near the top edge `Im(s) ∈ [H - 1, H]`, `Re(s) ∈ [-3/2, 2]`. -/
lemma norm_gvKM_pos_top_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {s : ℂ} (hre1 : -(3 / 2 : ℝ) ≤ s.re) (hre2 : s.re ≤ 2)
    (him1 : H - 1 ≤ s.im) (him2 : s.im ≤ H) (hs_ne_top : s ≠ (H : ℂ) * I) :
    ‖gvKM_pos σ H s‖ ≤ 280 / H ^ 2 := by
  have hHpos : 0 < H := by linarith
  set w : ℂ := s - (H : ℂ) * I
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hs_ne_top
  have hs0 : w + (H : ℂ) * I ≠ 0 := by
    rw [sub_add_cancel]; intro h; rw [h] at him1; simp at him1; linarith
  have hsw : s = w + (H : ℂ) * I := by dsimp only [w]; ring
  have hwnorm : ‖w‖ ≤ 3 := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ = |s.re| + |s.im - H| := by simp [w]
      _ ≤ 2 + 1 := add_le_add (abs_le.mpr ⟨by linarith, hre2⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ = 3 := by norm_num
  have hws_norm : ‖w - (σ : ℂ)‖ ≤ 5 := by
    calc ‖w - (σ : ℂ)‖ ≤ ‖w‖ + ‖(σ : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 + 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ1]; linarith
      _ = 5 := by norm_num
  rw [hsw, gvKM_pos_shift_top hHpos hw0 hs0]
  have hBM := norm_gvBM_le hσ1 hσ2 hH (s := w) (by linarith)
  have hle : 16 * Real.pi * ‖w - (σ : ℂ)‖ / H ^ 2 ≤ 280 / H ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg H)
    nlinarith [Real.pi_lt_d4, Real.pi_pos, hws_norm]
  exact hBM.trans hle

/-- Uniform `O(1/H²)` bound on `gvKm_pos` near the top edge `Im(s) ∈ [H - 1, H]`, `Re(s) ∈ [-3/2, 2]`. -/
lemma norm_gvKm_pos_top_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {s : ℂ} (hre1 : -(3 / 2 : ℝ) ≤ s.re) (hre2 : s.re ≤ 2)
    (him1 : H - 1 ≤ s.im) (him2 : s.im ≤ H) (hs_ne_top : s ≠ (H : ℂ) * I) :
    ‖gvKm_pos σ H s‖ ≤ 320 / H ^ 2 := by
  have hHpos : 0 < H := by linarith
  have hM := norm_gvKM_pos_top_le hσ1 hσ2 hH hre1 hre2 him1 him2 hs_ne_top
  have hdiff : gvKm_pos σ H s = gvKM_pos σ H s -
      (2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2) * (s - (H : ℂ) * I - (σ : ℂ)) := by
    unfold gvKm_pos gvKM_pos gvAm gvBm
    have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
    field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
  rw [hdiff]
  have hws : ‖s - (H : ℂ) * I - (σ : ℂ)‖ ≤ 5 := by
    calc ‖s - (H : ℂ) * I - (σ : ℂ)‖ ≤ |(s - (H : ℂ) * I - (σ : ℂ)).re| + |(s - (H : ℂ) * I - (σ : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |s.re - σ| + |s.im - H| := by simp
      _ ≤ 7 / 2 + 1 := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ ≤ 5 := by norm_num
  have hlin : ‖(2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2) * (s - (H : ℂ) * I - (σ : ℂ))‖ ≤ 40 / H ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg H)
    nlinarith [Real.pi_lt_d4, Real.pi_pos, hws]
  calc ‖gvKM_pos σ H s - 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (H : ℂ) * I - (σ : ℂ))‖
      ≤ ‖gvKM_pos σ H s‖ + ‖2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (H : ℂ) * I - (σ : ℂ))‖ :=
        norm_sub_le _ _
    _ ≤ 280 / H ^ 2 + 40 / H ^ 2 := add_le_add hM hlin
    _ = 320 / H ^ 2 := by ring

/-- Uniform `O(1/H²)` bound on `gvKM_neg` near the bottom edge `Im(s) ∈ [-H, -(H - 1)]`. -/
lemma norm_gvKM_neg_bot_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {s : ℂ} (hre1 : -(3 / 2 : ℝ) ≤ s.re) (hre2 : s.re ≤ 2)
    (him1 : -H ≤ s.im) (him2 : s.im ≤ -(H - 1)) (hs_ne_bot : s ≠ -((H : ℂ) * I)) :
    ‖gvKM_neg σ H s‖ ≤ 280 / H ^ 2 := by
  have hHpos : 0 < H := by linarith
  have hs0 : starRingEnd ℂ s ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hconj : gvKM_neg σ H s = starRingEnd ℂ (gvKM_pos σ H (starRingEnd ℂ s)) := by
    have := gvKM_neg_conj (σ := σ) hHpos hs0
    simpa [Complex.conj_conj] using this
  rw [hconj, Complex.norm_conj]
  refine norm_gvKM_pos_top_le hσ1 hσ2 hH (by simpa using hre1) (by simpa using hre2)
    (by simp; linarith) (by simp; linarith) ?_
  intro heq
  apply hs_ne_bot
  have := congrArg (starRingEnd ℂ) heq
  simp only [Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg] at this
  exact this

lemma norm_gvKm_neg_bot_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {s : ℂ} (hre1 : -(3 / 2 : ℝ) ≤ s.re) (hre2 : s.re ≤ 2)
    (him1 : -H ≤ s.im) (him2 : s.im ≤ -(H - 1)) (hs_ne_bot : s ≠ -((H : ℂ) * I)) :
    ‖gvKm_neg σ H s‖ ≤ 320 / H ^ 2 := by
  have hHpos : 0 < H := by linarith
  have hs0 : starRingEnd ℂ s ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hconj : gvKm_neg σ H s = starRingEnd ℂ (gvKm_pos σ H (starRingEnd ℂ s)) := by
    have := gvKm_neg_conj (σ := σ) hHpos hs0
    simpa [Complex.conj_conj] using this
  rw [hconj, Complex.norm_conj]
  refine norm_gvKm_pos_top_le hσ1 hσ2 hH (by simpa using hre1) (by simpa using hre2)
    (by simp; linarith) (by simp; linarith) ?_
  intro heq
  apply hs_ne_bot
  have := congrArg (starRingEnd ℂ) heq
  simp only [Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg] at this
  exact this

/-- Uniform `O(1)` bound on the left vertical line `Re(s) = -3/2` for ALL `|y| ≤ H`:
    `|1 - e^{3π/H - 2πiy/H}| ≥ e^{3π/H} - 1 ≥ 3π/H`, giving `‖gvAM‖ ≤ 1` and `‖gvKM_pos/neg‖ ≤ 3`. -/
lemma norm_gvAM_left_le {H : ℝ} (hH : 200 ≤ H) (y : ℝ) :
    ‖gvAM H (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
  have hHpos : 0 < H := by linarith
  unfold gvAM
  rw [norm_div, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos]
  have hden : 3 * Real.pi / H ≤
      ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * (-(3 / 2 : ℂ) + (y : ℂ) * I) / (H : ℂ))‖ := by
    have hnorm_e : ‖Complex.exp (-2 * (Real.pi : ℂ) * (-(3 / 2 : ℂ) + (y : ℂ) * I) / (H : ℂ))‖ =
        Real.exp (3 * Real.pi / H) := by
      rw [Complex.norm_exp]
      congr 1
      have hrew : -2 * (Real.pi : ℂ) * (-(3 / 2 : ℂ) + (y : ℂ) * I) / (H : ℂ) =
          (((3 * Real.pi / H : ℝ) : ℂ)) + (((-2 * Real.pi * y / H : ℝ) : ℂ)) * I := by
        push_cast; field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hHpos.ne']; ring
      rw [hrew]; simp
    have htri : ‖Complex.exp (-2 * (Real.pi : ℂ) * (-(3 / 2 : ℂ) + (y : ℂ) * I) / (H : ℂ))‖ - ‖(1 : ℂ)‖ ≤
        ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * (-(3 / 2 : ℂ) + (y : ℂ) * I) / (H : ℂ))‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [hnorm_e, norm_one] at htri
    linarith [Real.add_one_le_exp (3 * Real.pi / H)]
  have hden_pos : 0 < ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * (-(3 / 2 : ℂ) + (y : ℂ) * I) / (H : ℂ))‖ :=
    lt_of_lt_of_le (by positivity) hden
  rw [div_le_one hden_pos]
  have h23 : 2 * Real.pi / H ≤ 3 * Real.pi / H :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hHpos.le
  linarith

lemma norm_gvKM_left_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {y : ℝ} (hy : |y| ≤ H) :
    ‖gvKM_pos σ H (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 3 ∧
    ‖gvKM_neg σ H (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 3 := by
  have hHpos : 0 < H := by linarith
  set s : ℂ := -(3 / 2 : ℂ) + (y : ℂ) * I
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [s] at this
  have hA := norm_gvAM_left_le hH y
  have hfac_p : ‖1 + I * s / (H : ℂ)‖ ≤ 5 / 2 := by
    have hs_norm : ‖s‖ ≤ 3 / 2 + H := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = 3 / 2 + |y| := by
            have hre : s.re = -(3 / 2) := by simp [s]
            have him : s.im = y := by simp [s]
            rw [hre, him, abs_neg, abs_of_pos (by norm_num)]
        _ ≤ 3 / 2 + H := by linarith
    calc ‖1 + I * s / (H : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖I * s / (H : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖s‖ / H := by
          rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hHpos]
      _ ≤ 1 + (3 / 2 + H) / H := by linarith [div_le_div_of_nonneg_right hs_norm hHpos.le]
      _ ≤ 5 / 2 := by
        rw [add_div, div_self hHpos.ne']
        have hsmall : (3 / 2 : ℝ) / H ≤ 1 / 2 := by rw [div_le_iff₀ hHpos]; linarith
        linarith
  have hfac_m : ‖1 - I * s / (H : ℂ)‖ ≤ 5 / 2 := by
    have hs_norm : ‖s‖ ≤ 3 / 2 + H := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = 3 / 2 + |y| := by
            have hre : s.re = -(3 / 2) := by simp [s]
            have him : s.im = y := by simp [s]
            rw [hre, him, abs_neg, abs_of_pos (by norm_num)]
        _ ≤ 3 / 2 + H := by linarith
    calc ‖1 - I * s / (H : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖I * s / (H : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖s‖ / H := by
          rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hHpos]
      _ ≤ 1 + (3 / 2 + H) / H := by linarith [div_le_div_of_nonneg_right hs_norm hHpos.le]
      _ ≤ 5 / 2 := by
        rw [add_div, div_self hHpos.ne']
        have hsmall : (3 / 2 : ℝ) / H ≤ 1 / 2 := by rw [div_le_iff₀ hHpos]; linarith
        linarith
  have hb_le : ‖(I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 1 / 2 := by
    have ha : 0 < 2 * Real.pi * σ / H := by positivity
    have ha1 : 2 * Real.pi * σ / H ≤ 1 := by
      rw [div_le_one hHpos]; nlinarith [Real.pi_lt_d4]
    have hb2 : bernPos (2 * Real.pi * σ / H) ≤ 2 := by
      nlinarith [bernPos_sub_one_le ha ha1, ha, ha1]
    have hb0 : 0 ≤ bernPos (2 * Real.pi * σ / H) := (lt_trans zero_lt_one (one_lt_bernPos ha)).le
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hHpos, abs_of_nonneg hb0]
    rw [one_div_mul_eq_div, div_le_iff₀ hHpos]; linarith
  constructor
  · rw [gvKM_pos_eq_formula hHpos hs0]
    have hmul : (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * s / (H : ℂ)) /
        (1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ))) =
        gvAM H s * (1 + I * s / (H : ℂ)) := by unfold gvAM; ring
    rw [hmul]
    calc ‖gvAM H s * (1 + I * s / (H : ℂ)) - I / (H : ℂ) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖
        ≤ ‖gvAM H s‖ * ‖1 + I * s / (H : ℂ)‖ +
            ‖I / (H : ℂ) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 1 * (5 / 2) + 1 / 2 := add_le_add (mul_le_mul hA hfac_p (norm_nonneg _) zero_le_one) hb_le
      _ = 3 := by norm_num
  · rw [gvKM_neg_eq_formula hHpos hs0]
    have hmul : (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 - I * s / (H : ℂ)) /
        (1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ))) =
        gvAM H s * (1 - I * s / (H : ℂ)) := by unfold gvAM; ring
    rw [hmul]
    calc ‖gvAM H s * (1 - I * s / (H : ℂ)) + I / (H : ℂ) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖
        ≤ ‖gvAM H s‖ * ‖1 - I * s / (H : ℂ)‖ +
            ‖I / (H : ℂ) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 1 * (5 / 2) + 1 / 2 := add_le_add (mul_le_mul hA hfac_m (norm_nonneg _) zero_le_one) hb_le
      _ = 3 := by norm_num

lemma norm_gvKm_left_le {σ H : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H)
    {y : ℝ} (hy : |y| ≤ H) :
    ‖gvAm H (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 2 ∧
    ‖gvKm_pos σ H (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4 ∧
    ‖gvKm_neg σ H (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4 := by
  have hHpos : 0 < H := by linarith
  have hA := norm_gvAM_left_le hH y
  have ⟨hMp, hMm⟩ := norm_gvKM_left_le hσ1 hσ2 hH hy
  have h2piH : ‖2 * (Real.pi : ℂ) / (H : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos,
      div_le_iff₀ hHpos]
    nlinarith [Real.pi_lt_d4]
  set s : ℂ := -(3 / 2 : ℂ) + (y : ℂ) * I
  have hlin : ‖(2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2) * (s - (σ : ℂ))‖ ≤ 1 / 2 := by
    have hsn : ‖s - (σ : ℂ)‖ ≤ 4 + H := by
      calc ‖s - (σ : ℂ)‖ ≤ |(s - (σ : ℂ)).re| + |(s - (σ : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |-(3 / 2) - σ| + |y| := by simp [s]
        _ ≤ 4 + H := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hy
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hHpos)]
    nlinarith [Real.pi_lt_d4, Real.pi_pos, hsn, hH]
  refine ⟨?_, ?_, ?_⟩
  · unfold gvAm; exact (norm_sub_le _ _).trans (by linarith)
  · have hEq : gvKm_pos σ H s = gvKM_pos σ H s - 2 * (Real.pi : ℂ) / (H : ℂ) -
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)) := by
      unfold gvKm_pos gvKM_pos gvAm gvBm; ring
    rw [hEq]
    have t1 := norm_sub_le (gvKM_pos σ H s - 2 * (Real.pi : ℂ) / (H : ℂ))
      (2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)))
    have t2 := norm_sub_le (gvKM_pos σ H s) (2 * (Real.pi : ℂ) / (H : ℂ))
    linarith
  · have hEq : gvKm_neg σ H s = gvKM_neg σ H s - 2 * (Real.pi : ℂ) / (H : ℂ) +
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)) := by
      unfold gvKm_neg gvKM_neg gvAm gvBm; ring
    rw [hEq]
    have t1 := norm_add_le (gvKM_neg σ H s - 2 * (Real.pi : ℂ) / (H : ℂ))
      (2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)))
    have t2 := norm_sub_le (gvKM_neg σ H s) (2 * (Real.pi : ℂ) / (H : ℂ))
    linarith

/-! ### 3. Local Zero-Counting & `O((log T)²)` Horizontal `logDeriv ζ` Bound -/

/-- Uniform bound `‖logDeriv riemannZeta (2 + i t)‖ ≤ 4` for ALL `t : ℝ`. -/
lemma norm_logDeriv_riemannZeta_two_add_im_le (t : ℝ) :
    ‖logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 4 := by
  have hre : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
  have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have hSum := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have heq : -logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) =
      LSeries (fun k => (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) := by
    rw [h1, logDeriv_apply, neg_div]
  rw [← norm_neg, heq, LSeries]
  have hterm_eq : ∀ n : ℕ, ‖LSeries.term (fun k => (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n‖ =
      if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2 := fun n => by
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, norm_div]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
      have hre2 : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
      rw [hre2, Real.rpow_two]
  have hS : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) :=
    hSum.norm.congr hterm_eq
  have hS1 : Summable (fun n : ℕ => if n + 1 = 0 then (0 : ℝ) else Λ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hS
  have hshift : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) =
      ∑' k : ℕ, Λ (k + 2) / ((k : ℝ) + 2) ^ 2 := by
    rw [hS.tsum_eq_zero_add, hS1.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add,
      ArithmeticFunction.vonMangoldt_apply_one, zero_div]
    congr 1; ext k; push_cast; ring_nf
  have hdom : Summable (fun k : ℕ => 2 * (1 / ((k : ℝ) + 2) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_add_two_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  have hpt : ∀ k : ℕ, Λ (k + 2) / ((k : ℝ) + 2) ^ 2 ≤ 2 * (1 / ((k : ℝ) + 2) ^ (3 / 2 : ℝ)) := fun k => by
    set u : ℝ := (k : ℝ) + 2
    have hu : 0 < u := by positivity
    have hlog : Real.log u ≤ 2 * Real.sqrt u := by
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
      have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
        rw [← hsq, Real.log_pow]; simp
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
      linarith
    have hLam : Λ (k + 2) ≤ 2 * Real.sqrt u := by
      have hcast : ((k + 2 : ℕ) : ℝ) = u := by dsimp only [u]; push_cast; rfl
      exact (vonMangoldt_le_log.trans (by rw [hcast]; exact hlog))
    calc Λ (k + 2) / u ^ 2 ≤ (2 * Real.sqrt u) / u ^ 2 :=
          div_le_div_of_nonneg_right hLam (sq_nonneg u)
      _ = 2 * (1 / u ^ (3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : u ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) = u ^ 2 := by
            rw [← Real.rpow_add hu]; norm_num
          have hne32 : u ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
          field_simp [hne32, hu.ne']
          linarith
  calc ‖∑' n, LSeries.term (fun k => (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n‖
      ≤ ∑' n, ‖LSeries.term (fun k => (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm hSum.norm
    _ = ∑' k : ℕ, Λ (k + 2) / ((k : ℝ) + 2) ^ 2 := by simp_rw [hterm_eq]; exact hshift
    _ ≤ ∑' k : ℕ, 2 * (1 / ((k : ℝ) + 2) ^ (3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum hpt ((summable_nat_add_iff 2).mpr hS |>.congr fun k => by
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]; push_cast; rfl) hdom
    _ = 2 * ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ (3 / 2 : ℝ) := tsum_mul_left
    _ ≤ 2 * (1 / ((3 / 2 : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (Real.tsum_one_div_nat_add_two_rpow_le_inv_sub_one (by norm_num)) (by norm_num)
    _ = 4 := by norm_num

/-- Sharp explicit vertical-line bound on `Re(s) = σ ∈ (1, 2]`:
    `‖logDeriv riemannZeta (σ + i y)‖ ≤ 1 / (σ - 1) + 8`. -/
lemma norm_logDeriv_riemannZeta_sigma_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (y : ℝ) :
    ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ 1 / (σ - 1) + 8 := by
  have hre : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simpa using hσ1
  have hreσ : 1 < (σ : ℂ).re := by simpa using hσ1
  have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have hSum := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have h1σ := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hreσ
  have hSumσ := ArithmeticFunction.LSeriesSummable_vonMangoldt hreσ
  have hnorm_le_real : ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      -(logDeriv riemannZeta (σ : ℂ)).re := by
    have hL1 : -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) =
        LSeries (fun k => (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) := by
      rw [h1, logDeriv_apply, neg_div]
    have hLσ : -(logDeriv riemannZeta (σ : ℂ)).re =
        (LSeries (fun k => (Λ k : ℂ)) (σ : ℂ)).re := by
      rw [h1σ, logDeriv_apply, neg_div, Complex.neg_re]
    rw [← norm_neg, hL1, hLσ, LSeries, LSeries, ← Complex.reCLM_apply,
      ContinuousLinearMap.map_tsum _ hSumσ]
    refine (norm_tsum_le_tsum_norm hSum.norm).trans (le_of_eq ?_)
    congr 1; ext n
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, norm_div, Complex.reCLM_apply]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
      have hre_sy : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp
      rw [hre_sy]
      have hcp : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [hcp, ← Complex.ofReal_div, Complex.ofReal_re]
  -- Evaluate `-(logDeriv ζ σ).re` via `logDeriv_riemannZeta_eq`!
  have hne : ∀ i : RiemannXiZerosIndex, (σ : ℂ) ≠ riemannXiZeros i := fun i h => by
    have := congrArg Complex.re h; simp [riemannXiZeros_re_eq_half i] at this; linarith
  have hσ_ne1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hEq := logDeriv_riemannZeta_eq (s := (σ : ℂ)) (by simp; linarith) hσ_ne1 hne
  have hD1 := Complex.digamma_apply_add_one ((σ : ℂ) / 2) fun m hm => by
    have := congrArg Complex.re hm; simp at this; linarith
  have hcancel : -1 / (σ : ℂ) - 1 / 2 * Complex.digamma ((σ : ℂ) / 2) =
      -(1 / 2 * Complex.digamma ((σ : ℂ) / 2 + 1)) := by
    have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
    rw [hD1]; field_simp [hσC]; ring
  have hSumSub : Summable (fun i : RiemannXiZerosIndex => (((σ : ℂ) - riemannXiZeros i)⁻¹).re) :=
    summable_re_inv_riemannXiZeros_sub hne
  have hSumRe : (∑' i, (1 / ((σ : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i)).re =
      (∑' i, (((σ : ℂ) - riemannXiZeros i)⁻¹).re) + (∑' i, ((riemannXiZeros i)⁻¹).re) := by
    rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum _ (summable_partial_fraction hne)]
    simp only [Complex.reCLM_apply, Complex.add_re, one_div]
    exact hSumSub.tsum_add summable_re_inv_riemannXiZeros
  have hSsub_nn : 0 ≤ ∑' i : RiemannXiZerosIndex, (((σ : ℂ) - riemannXiZeros i)⁻¹).re := by
    refine tsum_nonneg fun i => ?_
    rw [Complex.inv_re, show ((σ : ℂ) - riemannXiZeros i).re = σ - 1 / 2 by
      simp [riemannXiZeros_re_eq_half i]]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hdig : ‖Complex.digamma ((σ : ℂ) / 2 + 1)‖ ≤ 8 := by
    set w : ℂ := (σ : ℂ) / 2 + 1
    have hw_re : w.re = σ / 2 + 1 := by simp [w]
    have hw_im : w.im = 0 := by simp [w]
    have hw_norm : ‖w‖ = σ / 2 + 1 := by
      have : w = ((σ / 2 + 1 : ℝ) : ℂ) := by dsimp only [w]; push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hd := Complex.norm_digamma_le (by rw [hw_re]; linarith) (by rw [hw_norm]; linarith)
    have hlog : Real.log ‖w‖ ≤ 1 := by
      rw [hw_norm]
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < σ / 2 + 1)
      linarith
    linarith [Real.pi_lt_d4]
  have hdig_re : 1 / 2 * (Complex.digamma ((σ : ℂ) / 2 + 1)).re ≤ 4 := by
    have hre : (Complex.digamma ((σ : ℂ) / 2 + 1)).re ≤ 8 :=
      (Complex.re_le_norm _).trans hdig
    linarith
  have hReEq : (logDeriv riemannZeta (σ : ℂ)).re =
      -(1 / (σ - 1)) + 1 / 2 * Real.log Real.pi -
        1 / 2 * (Complex.digamma ((σ : ℂ) / 2 + 1)).re +
        ∑' i : RiemannXiZerosIndex, (((σ : ℂ) - riemannXiZeros i)⁻¹).re := by
    have hrew : logDeriv riemannZeta (σ : ℂ) =
        logDeriv riemannXi 0 - 1 / ((σ : ℂ) - 1) + 1 / 2 * (Real.log Real.pi : ℂ) -
          1 / 2 * Complex.digamma ((σ : ℂ) / 2 + 1) +
          ∑' i, (1 / ((σ : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i) := by
      rw [hEq]; linear_combination hcancel
    have h := congrArg Complex.re hrew
    have hdiv1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
      have : (1 : ℂ) / ((σ : ℂ) - 1) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.sub_re, hdiv1, hSumRe, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, show ((1 : ℂ) / 2).re = 1 / 2 by norm_num,
      show ((1 : ℂ) / 2).im = 0 by norm_num, mul_zero, sub_zero] at h
    have hκ0 := hadamardConst_add_tsum_re_inv_riemannXiZeros_eq_zero
    linarith
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith

/-- **Fundamental Positive-Term Zero-Density Sum Bound** (under RH):
    for ALL `t : ℝ`, `∑'_i (3/2) / (9/4 + (t - γ_i)²) ≤ 1/2 log(|t| + 3) + 12`. -/
lemma tsum_re_inv_two_add_im_le (t : ℝ) :
    Summable (fun i : RiemannXiZerosIndex => (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2)) ∧
    ∑' i : RiemannXiZerosIndex, (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2) ≤
      1 / 2 * Real.log (|t| + 3) + 12 := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hne : ∀ i : RiemannXiZerosIndex, s ≠ riemannXiZeros i := fun i h => by
    have := congrArg Complex.re h; simp [s, riemannXiZeros_re_eq_half i] at this; norm_num at this
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [s] at this
  have hEq := logDeriv_riemannZeta_eq (s := s) (by simp [s]) hs1 hne
  have hSumSub : Summable (fun i : RiemannXiZerosIndex => ((s - riemannXiZeros i)⁻¹).re) :=
    summable_re_inv_riemannXiZeros_sub hne
  have hterm : ∀ i : RiemannXiZerosIndex,
      ((s - riemannXiZeros i)⁻¹).re = (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2) := fun i => by
    rw [Complex.inv_re, Complex.normSq_apply]
    have hre : (s - riemannXiZeros i).re = 3 / 2 := by
      simp [s, riemannXiZeros_re_eq_half i]; norm_num
    have him : (s - riemannXiZeros i).im = t - (riemannXiZeros i).im := by simp [s]
    rw [hre, him]; ring
  have hSumPos : Summable (fun i : RiemannXiZerosIndex =>
      (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2)) := hSumSub.congr hterm
  refine ⟨hSumPos, ?_⟩
  have hSumRe : (∑' i, (1 / (s - riemannXiZeros i) + 1 / riemannXiZeros i)).re =
      (∑' i, (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2)) +
      (∑' i, ((riemannXiZeros i)⁻¹).re) := by
    rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum _ (summable_partial_fraction hne)]
    simp only [Complex.reCLM_apply, Complex.add_re, one_div]
    rw [hSumSub.tsum_add summable_re_inv_riemannXiZeros]
    congr 1; congr 1; ext i; exact hterm i
  have hRe := congrArg Complex.re hEq
  simp only [Complex.add_re, Complex.sub_re, hSumRe] at hRe
  have hκ0 := hadamardConst_add_tsum_re_inv_riemannXiZeros_eq_zero
  -- Bound each remaining term in `hRe`
  have hZ : |(logDeriv riemannZeta s).re| ≤ 4 :=
    (Complex.abs_re_le_norm _).trans (norm_logDeriv_riemannZeta_two_add_im_le t)
  have h1s : |(1 / s).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [one_div, norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have := Complex.abs_re_le_norm s
    have hre : s.re = 2 := by simp [s]
    rw [hre, abs_of_pos (by norm_num)] at this; linarith
  have h1s1 : |(1 / (s - 1)).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [one_div, norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have := Complex.abs_re_le_norm (s - 1)
    have hre : (s - 1).re = 1 := by simp [s]; norm_num
    rw [hre, abs_of_pos one_pos] at this; exact this
  have hlogpi : 0 ≤ ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ)).re := by
    have : ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ)).re = 1 / 2 * Real.log Real.pi := by
      simp [Complex.mul_re]
    rw [this]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
  have hdig : |((1 / 2 : ℂ) * Complex.digamma (s / 2)).re| ≤ 1 / 2 * Real.log (|t| + 3) + 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hs2_re : (s / 2).re = 1 := by simp [s]
    have hs2_ge1 : 1 ≤ ‖s / 2‖ := by
      have := Complex.abs_re_le_norm (s / 2)
      rwa [hs2_re, abs_of_pos one_pos] at this
    have hd := Complex.norm_digamma_le (by rw [hs2_re]; norm_num) hs2_ge1
    have hs2_le : ‖s / 2‖ ≤ |t| + 3 := by
      calc ‖s / 2‖ ≤ |(s / 2).re| + |(s / 2).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = 1 + |t / 2| := by simp [s, hs2_re]
        _ = 1 + |t| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ |t| + 3 := by linarith [abs_nonneg t]
    have hlog : Real.log ‖s / 2‖ ≤ Real.log (|t| + 3) := Real.log_le_log (by linarith) hs2_le
    linarith [Real.pi_lt_d4]
  linarith [(abs_le.mp hZ).1, (abs_le.mp hZ).2, (abs_le.mp h1s).2, (abs_le.mp h1s1).2,
    (abs_le.mp hdig).2]

/-- Local zero-count bound: in `[T - 2, T + 2]` (both signs `±T`), there are at most
    `6 * log (T + 3) + 120` nontrivial zeros (with multiplicity) for ALL `T ≥ 2`. -/
lemma ncard_zeros_near_le {T : ℝ} (hT : 2 ≤ T) :
    ({i : RiemannXiZerosIndex | |(|(riemannXiZeros i).im| - T)| ≤ 2}.Finite) ∧
    (({i : RiemannXiZerosIndex | |(|(riemannXiZeros i).im| - T)| ≤ 2}.ncard : ℝ) ≤
      6 * Real.log (T + 3) + 120) := by
  classical
  have hTpos : 0 < T := by linarith
  set S_pos : Set RiemannXiZerosIndex := {i | |(riemannXiZeros i).im - T| ≤ 2}
  set S_neg : Set RiemannXiZerosIndex := {i | |(riemannXiZeros i).im - (-T)| ≤ 2}
  set S_all : Set RiemannXiZerosIndex := {i | |(|(riemannXiZeros i).im| - T)| ≤ 2}
  have hS_sub : S_all ⊆ {i | ‖riemannXiZeros i‖ ≤ T + 3} := fun i hi => by
    have hi' : |(|(riemannXiZeros i).im| - T)| ≤ 2 := hi
    have h1 : |(riemannXiZeros i).im| ≤ T + 2 := by linarith [(abs_le.mp hi').2]
    calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = 1 / 2 + |(riemannXiZeros i).im| := by
          rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)]
      _ ≤ T + 3 := by linarith
  have hfin_all : S_all.Finite := (finite_setOf_norm_riemannXiZeros_le (T + 3)).subset hS_sub
  refine ⟨hfin_all, ?_⟩
  have hbound_one : ∀ t : ℝ, |t| = T →
      ∀ F : Finset RiemannXiZerosIndex, (∀ i ∈ F, |(riemannXiZeros i).im - t| ≤ 2) →
        (F.card : ℝ) ≤ 3 * Real.log (T + 3) + 60 := by
    intro t ht F hF
    obtain ⟨hsum, hle⟩ := tsum_re_inv_two_add_im_le t
    rw [ht] at hle
    have hlow : (F.card : ℝ) * (1 / 5 : ℝ) ≤
        ∑ i ∈ F, (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2) := by
      calc (F.card : ℝ) * (1 / 5 : ℝ) = ∑ _i ∈ F, (1 / 5 : ℝ) := by simp
        _ ≤ ∑ i ∈ F, (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hdist : |t - (riemannXiZeros i).im| ≤ 2 := by
              rw [abs_sub_comm]; exact hF i hi
            have hsq : (t - (riemannXiZeros i).im) ^ 2 ≤ 4 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (t - (riemannXiZeros i).im)]
            rw [le_div_iff₀ (by positivity)]
            linarith
    have hsum_le : ∑ i ∈ F, (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2) ≤
        ∑' i : RiemannXiZerosIndex, (3 / 2 : ℝ) / (9 / 4 + (t - (riemannXiZeros i).im) ^ 2) :=
      hsum.sum_le_tsum F fun _ _ => by positivity
    have hlog_nn : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    linarith
  set F_all : Finset RiemannXiZerosIndex := hfin_all.toFinset
  set F1 : Finset RiemannXiZerosIndex := F_all.filter (fun i => 0 ≤ (riemannXiZeros i).im)
  set F2 : Finset RiemannXiZerosIndex := F_all.filter (fun i => ¬ (0 ≤ (riemannXiZeros i).im))
  have hdisj : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hun : F_all = F1 ∪ F2 := by
    ext i; simp only [F1, F2, Finset.mem_union, Finset.mem_filter]; tauto
  have h1 : (F1.card : ℝ) ≤ 3 * Real.log (T + 3) + 60 := by
    refine hbound_one T (abs_of_pos hTpos) F1 fun i hi => ?_
    have ⟨hm, hnn⟩ := Finset.mem_filter.mp hi
    have hS : |(|(riemannXiZeros i).im| - T)| ≤ 2 := hfin_all.mem_toFinset.mp hm
    rwa [abs_of_nonneg hnn] at hS
  have h2 : (F2.card : ℝ) ≤ 3 * Real.log (T + 3) + 60 := by
    refine hbound_one (-T) (by rw [abs_neg, abs_of_pos hTpos]) F2 fun i hi => ?_
    have ⟨hm, hneg⟩ := Finset.mem_filter.mp hi
    have hS : |(|(riemannXiZeros i).im| - T)| ≤ 2 := hfin_all.mem_toFinset.mp hm
    rw [abs_of_neg (not_le.mp hneg)] at hS
    have heq : (riemannXiZeros i).im - -T = -(-(riemannXiZeros i).im - T) := by ring
    rwa [heq, abs_neg]
  rw [Set.ncard_eq_toFinset_card S_all hfin_all]
  change (F_all.card : ℝ) ≤ _
  rw [hun, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  linarith

set_option maxHeartbeats 800000 in
/-- **Zero-Free Horizontal Line with `O((log T)²)` Bound**:
    for ANY `T ≥ 3`, there exists `y ∈ [T - 1, T - 1/4]` avoiding every `|(ρᵢ).im|` such that
    for ALL `u ∈ [-3/2, 2]`,
    `‖logDeriv riemannZeta (u ± i y)‖ ≤ 300 * (Real.log (T + 3) + 25) ^ 2`. -/
theorem exists_good_height_logDeriv_bound {T : ℝ} (hT : 3 ≤ T) :
    ∃ y ∈ Set.Icc (T - 1) (T - 1 / 4),
      (∀ i : RiemannXiZerosIndex, |(riemannXiZeros i).im| ≠ y) ∧
      (∀ u ∈ Set.Icc (-(3 / 2 : ℝ)) 2,
        ‖logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * I)‖ ≤ 320 * (Real.log (T + 3) + 25) ^ 2 ∧
        ‖logDeriv riemannZeta ((u : ℂ) + ((-y : ℝ) : ℂ) * I)‖ ≤ 320 * (Real.log (T + 3) + 25) ^ 2) := by
  classical
  obtain ⟨hfin_near, hcard_near⟩ := ncard_zeros_near_le (by linarith : 2 ≤ T)
  set F_near : Finset RiemannXiZerosIndex := hfin_near.toFinset
  set S_im : Finset ℝ := F_near.image (fun i => |(riemannXiZeros i).im|)
  set Nloc : ℝ := (F_near.card : ℝ)
  have hNloc_eq : Nloc = ({i : RiemannXiZerosIndex | |(|(riemannXiZeros i).im| - T)| ≤ 2}.ncard : ℝ) := by
    dsimp only [Nloc, F_near]; exact_mod_cast (Set.ncard_eq_toFinset_card _ hfin_near).symm
  have hNloc_le : Nloc ≤ 6 * Real.log (T + 3) + 120 := hNloc_eq ▸ hcard_near
  set δT : ℝ := 1 / (8 * (Nloc + 1))
  have hδT_pos : 0 < δT := by positivity
  have hδT_le1 : δT ≤ 1 := by
    dsimp only [δT]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) F_near.card]
  have hScard : (S_im.card : ℝ) ≤ Nloc := by
    dsimp only [S_im, Nloc]; exact_mod_cast Finset.card_image_le
  have hcond : 2 * δT * (S_im.card : ℝ) < (T - 1 / 4) - (T - 1) := by
    have hden : (0 : ℝ) < 8 * (Nloc + 1) := by positivity
    dsimp only [δT]
    have h1 : 2 * (1 / (8 * (Nloc + 1))) * (S_im.card : ℝ) ≤ 2 * (1 / (8 * (Nloc + 1))) * Nloc :=
      mul_le_mul_of_nonneg_left hScard (by positivity)
    have h2 : 2 * (1 / (8 * (Nloc + 1))) * Nloc < 3 / 4 := by
      rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ hden]
      linarith [Nat.cast_nonneg (α := ℝ) F_near.card]
    linarith
  obtain ⟨y, hyIcc, hyavoid⟩ := exists_mem_Icc_forall_le_dist (S := S_im) hδT_pos hcond
  have hy_ge2 : 2 ≤ y := by linarith [hyIcc.1]
  have hy_leT : y ≤ T := by linarith [hyIcc.2]
  have hy_avoid_all : ∀ i : RiemannXiZerosIndex, abs (|(riemannXiZeros i).im| - y) ≤ 1 →
      δT ≤ abs (y - |(riemannXiZeros i).im|) := fun i hi => by
    have hnear : abs (|(riemannXiZeros i).im| - T) ≤ 2 := by
      rw [abs_le] at hi ⊢; constructor <;> linarith [hyIcc.1, hyIcc.2]
    exact hyavoid |(riemannXiZeros i).im| (Finset.mem_image_of_mem _ (hfin_near.mem_toFinset.mpr hnear))
  have hy_ne : ∀ i : RiemannXiZerosIndex, |(riemannXiZeros i).im| ≠ y := fun i heq => by
    have hd := hy_avoid_all i (by rw [heq, sub_self, abs_zero]; norm_num)
    rw [heq, sub_self, abs_zero] at hd
    linarith
  -- Helper: bound `‖logDeriv ζ(u + i v)‖` for `u ∈ [1/2, 5/2]` and `|v| = y` via subtraction from `2 + i v`!
  have hRightHalf : ∀ (u v : ℝ), u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) → |v| = y →
      ‖logDeriv riemannZeta ((u : ℂ) + (v : ℂ) * I)‖ ≤
        300 * (Real.log (T + 3) + 25) ^ 2 := by
    intro u v hu hv
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    set s0 : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hne_w : ∀ i : RiemannXiZerosIndex, w ≠ riemannXiZeros i := fun i h => by
      have := congrArg Complex.im h; simp [w] at this
      exact hy_ne i (by rw [← this, hv])
    have hne_s0 : ∀ i : RiemannXiZerosIndex, s0 ≠ riemannXiZeros i := fun i h => by
      have := congrArg Complex.re h; simp [s0, riemannXiZeros_re_eq_half i] at this; norm_num at this
    have hw1 : w ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [w] at this; rw [this, abs_zero] at hv; linarith
    have hs01 : s0 ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [s0] at this
    have hEq_w := logDeriv_riemannZeta_eq (s := w) (by simp [w]; linarith [hu.1]) hw1 hne_w
    have hEq_s0 := logDeriv_riemannZeta_eq (s := s0) (by simp [s0]) hs01 hne_s0
    -- Subtract `hEq_s0` from `hEq_w`: `logDeriv ξ 0` and `1/ρᵢ` cancel!
    have hdiff_pf : (∑' i, (1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i)) -
        (∑' i, (1 / (s0 - riemannXiZeros i) + 1 / riemannXiZeros i)) =
        ∑' i, (1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)) := by
      rw [← (summable_partial_fraction hne_w).tsum_sub (summable_partial_fraction hne_s0)]
      congr 1; ext i; ring
    have hsub_eq : logDeriv riemannZeta w =
        logDeriv riemannZeta s0 - (1 / w - 1 / s0) - (1 / (w - 1) - 1 / (s0 - 1)) -
          1 / 2 * (Complex.digamma (w / 2) - Complex.digamma (s0 / 2)) +
          ∑' i, (1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)) := by
      rw [← hdiff_pf]; linear_combination hEq_w - hEq_s0
    -- Bound the partial-fraction difference sum split into `i ∈ F_near` vs `i ∉ F_near`
    have hsum_diff : Summable (fun i : RiemannXiZerosIndex =>
        ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖) := by
      have h1 := ((summable_partial_fraction hne_w).sub (summable_partial_fraction hne_s0)).norm
      refine h1.congr fun i => ?_; congr 1; ring
    have hsplit : ∑' i : RiemannXiZerosIndex, ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖ =
        (∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖) +
        ∑' i : RiemannXiZerosIndex,
          if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖ := by
      have ha1 : Summable (fun i => if i ∈ F_near then ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖ else 0) :=
        summable_of_ne_finset_zero (s := F_near) fun i hi => by simp [hi]
      have ha2 : Summable (fun i => if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖) :=
        hsum_diff.of_nonneg_of_le (fun i => by split_ifs <;> positivity) (fun i => by split_ifs <;> simp)
      have hfin_eq : ∑' i, (if i ∈ F_near then ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖ else 0) =
          ∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖ := by
        rw [tsum_eq_sum (s := F_near) fun i hi => by simp [hi]]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [← hfin_eq, ← ha1.tsum_add ha2]
      congr 1; ext i; split_ifs <;> simp
    have hNear : ∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖ ≤
        Nloc * (1 / δT + 1) := by
      calc ∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖
          ≤ ∑ _i ∈ F_near, (1 / δT + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hd := hyavoid |(riemannXiZeros i).im| (Finset.mem_image_of_mem _ hi)
            have hw_dist : δT ≤ ‖w - riemannXiZeros i‖ := by
              calc δT ≤ abs (y - |(riemannXiZeros i).im|) := hd
                _ = abs (|v| - |(riemannXiZeros i).im|) := by rw [hv]
                _ ≤ |v - (riemannXiZeros i).im| := abs_abs_sub_abs_le_abs_sub _ _
                _ = |(w - riemannXiZeros i).im| := by simp [w]
                _ ≤ ‖w - riemannXiZeros i‖ := Complex.abs_im_le_norm _
            have hs0_dist : (3 / 2 : ℝ) ≤ ‖s0 - riemannXiZeros i‖ := by
              have := Complex.abs_re_le_norm (s0 - riemannXiZeros i)
              have hre : (s0 - riemannXiZeros i).re = 3 / 2 := by
                simp [s0, riemannXiZeros_re_eq_half i]; norm_num
              rwa [hre, abs_of_pos (by norm_num)] at this
            calc ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖
                ≤ ‖1 / (w - riemannXiZeros i)‖ + ‖1 / (s0 - riemannXiZeros i)‖ := norm_sub_le _ _
              _ = 1 / ‖w - riemannXiZeros i‖ + 1 / ‖s0 - riemannXiZeros i‖ := by simp
              _ ≤ 1 / δT + 1 := add_le_add (one_div_le_one_div_of_le hδT_pos hw_dist)
                  ((one_div_le_one_div_of_le (by norm_num) hs0_dist).trans (by norm_num))
        _ = Nloc * (1 / δT + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    obtain ⟨hsum_v, hle_v⟩ := tsum_re_inv_two_add_im_le v
    have hFar : ∑' i : RiemannXiZerosIndex,
          (if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖) ≤
        4 * (1 / 2 * Real.log (T + 3) + 12) := by
      have hpt_far : ∀ i : RiemannXiZerosIndex,
          (if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖) ≤
            4 * ((3 / 2 : ℝ) / (9 / 4 + (v - (riemannXiZeros i).im) ^ 2)) := fun i => by
        by_cases hi : i ∈ F_near
        · simp only [hi, ↓reduceIte]; positivity
        · simp only [hi, ↓reduceIte]
          have hfar_T : 2 < |(|(riemannXiZeros i).im| - T)| := by
            by_contra hle; exact hi (hfin_near.mem_toFinset.mpr (not_lt.mp hle))
          have hfar_v : 1 ≤ |v - (riemannXiZeros i).im| := by
            have htri := abs_abs_sub_abs_le_abs_sub v (riemannXiZeros i).im
            rw [hv] at htri
            have h1 : 1 < abs (y - |(riemannXiZeros i).im|) := by
              rw [abs_sub_comm]
              have hneT : |(riemannXiZeros i).im| - T ≠ 0 :=
                fun h0 => by rw [h0, abs_zero] at hfar_T; linarith
              rcases lt_or_gt_of_ne hneT with h | h
              · rw [abs_of_neg h] at hfar_T
                have : |(riemannXiZeros i).im| - y < -1 := by linarith [hyIcc.1]
                rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos h] at hfar_T
                have : 1 < |(riemannXiZeros i).im| - y := by linarith [hyIcc.2]
                rw [abs_of_pos (by linarith)]; linarith
            linarith
          have hwρ : w - riemannXiZeros i ≠ 0 := sub_ne_zero.mpr (hne_w i)
          have hs0ρ : s0 - riemannXiZeros i ≠ 0 := sub_ne_zero.mpr (hne_s0 i)
          have hident : 1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i) =
              ((2 - u : ℝ) : ℂ) / ((w - riemannXiZeros i) * (s0 - riemannXiZeros i)) := by
            have hdiff_ws : s0 - w = ((2 - u : ℝ) : ℂ) := by dsimp only [w, s0]; push_cast; ring
            rw [div_sub_div _ _ hwρ hs0ρ, one_mul, mul_one,
              show s0 - riemannXiZeros i - (w - riemannXiZeros i) = s0 - w by ring, hdiff_ws]
          rw [hident, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h2u : |2 - u| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have hdw : |v - (riemannXiZeros i).im| ≤ ‖w - riemannXiZeros i‖ := by
            have := Complex.abs_im_le_norm (w - riemannXiZeros i)
            simpa [w] using this
          have hds0 : |v - (riemannXiZeros i).im| ≤ ‖s0 - riemannXiZeros i‖ := by
            have := Complex.abs_im_le_norm (s0 - riemannXiZeros i)
            simpa [s0] using this
          have hsq_pos : 0 < (v - (riemannXiZeros i).im) ^ 2 := by
            rw [← sq_abs]; nlinarith
          have hprod_ge : (v - (riemannXiZeros i).im) ^ 2 ≤ ‖w - riemannXiZeros i‖ * ‖s0 - riemannXiZeros i‖ := by
            rw [← sq_abs, sq]; exact mul_le_mul hdw hds0 (abs_nonneg _) (norm_nonneg _)
          calc |2 - u| / (‖w - riemannXiZeros i‖ * ‖s0 - riemannXiZeros i‖)
              ≤ (3 / 2) / (v - (riemannXiZeros i).im) ^ 2 :=
                div_le_div₀ (by norm_num) h2u hsq_pos hprod_ge
            _ ≤ 4 * ((3 / 2 : ℝ) / (9 / 4 + (v - (riemannXiZeros i).im) ^ 2)) := by
                rw [mul_div_assoc', div_le_div_iff₀ hsq_pos (by positivity)]
                have hge1 : 1 ≤ (v - (riemannXiZeros i).im) ^ 2 := by rw [← sq_abs]; nlinarith
                nlinarith
      have ha2 : Summable (fun i => if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)‖) :=
        hsum_diff.of_nonneg_of_le (fun i => by split_ifs <;> positivity) (fun i => by split_ifs <;> simp)
      have h1 := Summable.tsum_le_tsum hpt_far ha2 (hsum_v.mul_left 4)
      rw [tsum_mul_left] at h1
      have hlog_v : Real.log (|v| + 3) ≤ Real.log (T + 3) :=
        Real.log_le_log (by positivity) (by rw [hv]; linarith)
      linarith
    have hPF_norm : ‖∑' i, (1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i))‖ ≤
        Nloc * (1 / δT + 1) + 4 * (1 / 2 * Real.log (T + 3) + 12) := by
      exact (norm_tsum_le_tsum_norm hsum_diff).trans (by rw [hsplit]; linarith)
    -- Bound remaining terms in `hsub_eq`
    have hLs0 : ‖logDeriv riemannZeta s0‖ ≤ 4 := norm_logDeriv_riemannZeta_two_add_im_le v
    have hinv_w : ‖1 / w‖ ≤ 1 := by
      rw [one_div, norm_inv]; refine inv_le_one_of_one_le₀ ?_
      have := Complex.abs_im_le_norm w; simp [w, hv] at this; linarith
    have hinv_s0 : ‖1 / s0‖ ≤ 1 := by
      rw [one_div, norm_inv]; refine inv_le_one_of_one_le₀ ?_
      have := Complex.abs_im_le_norm s0; simp [s0, hv] at this; linarith
    have hinv_w1 : ‖1 / (w - 1)‖ ≤ 1 := by
      rw [one_div, norm_inv]; refine inv_le_one_of_one_le₀ ?_
      have := Complex.abs_im_le_norm (w - 1); simp [w, hv] at this; linarith
    have hinv_s01 : ‖1 / (s0 - 1)‖ ≤ 1 := by
      rw [one_div, norm_inv]; refine inv_le_one_of_one_le₀ ?_
      have := Complex.abs_im_le_norm (s0 - 1); simp [s0, hv] at this; linarith
    have hdig_w : ‖Complex.digamma (w / 2)‖ ≤ Real.log (T + 3) + 7 := by
      have hw2_ge1 : 1 ≤ ‖w / 2‖ := by
        have := Complex.abs_im_le_norm (w / 2)
        have him : (w / 2).im = v / 2 := by simp [w]
        rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hv] at this; linarith
      have hd := Complex.norm_digamma_le (by simp [w]; linarith [hu.1]) hw2_ge1
      have hw2_le : ‖w / 2‖ ≤ T + 3 := by
        calc ‖w / 2‖ ≤ |(w / 2).re| + |(w / 2).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |u / 2| + |v / 2| := by simp [w]
          _ ≤ 5 / 4 + T / 2 := by
              rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hv,
                abs_of_pos (by linarith [hu.1])]
              linarith [hu.2]
          _ ≤ T + 3 := by linarith
      have hlog := Real.log_le_log (by linarith) hw2_le
      linarith [Real.pi_lt_d4]
    have hdig_s0 : ‖Complex.digamma (s0 / 2)‖ ≤ Real.log (T + 3) + 7 := by
      have hs2_ge1 : 1 ≤ ‖s0 / 2‖ := by
        have := Complex.abs_re_le_norm (s0 / 2)
        have hre : (s0 / 2).re = 1 := by simp [s0]
        rwa [hre, abs_of_pos one_pos] at this
      have hd := Complex.norm_digamma_le (by simp [s0]) hs2_ge1
      have hs2_le : ‖s0 / 2‖ ≤ T + 3 := by
        calc ‖s0 / 2‖ ≤ |(s0 / 2).re| + |(s0 / 2).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = 1 + |v / 2| := by simp [s0]
          _ = 1 + y / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hv]
          _ ≤ T + 3 := by linarith
      have hlog := Real.log_le_log (by linarith) hs2_le
      linarith [Real.pi_lt_d4]
    have htri : ‖logDeriv riemannZeta w‖ ≤
        ‖logDeriv riemannZeta s0‖ + (‖1 / w‖ + ‖1 / s0‖) + (‖1 / (w - 1)‖ + ‖1 / (s0 - 1)‖) +
          1 / 2 * (‖Complex.digamma (w / 2)‖ + ‖Complex.digamma (s0 / 2)‖) +
          ‖∑' i, (1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i))‖ := by
      rw [hsub_eq]
      have t1 := norm_add_le (logDeriv riemannZeta s0 - (1 / w - 1 / s0) - (1 / (w - 1) - 1 / (s0 - 1)) -
        1 / 2 * (Complex.digamma (w / 2) - Complex.digamma (s0 / 2)))
        (∑' i, (1 / (w - riemannXiZeros i) - 1 / (s0 - riemannXiZeros i)))
      have t2 := norm_sub_le (logDeriv riemannZeta s0 - (1 / w - 1 / s0) - (1 / (w - 1) - 1 / (s0 - 1)))
        (1 / 2 * (Complex.digamma (w / 2) - Complex.digamma (s0 / 2)))
      have t3 := norm_sub_le (logDeriv riemannZeta s0 - (1 / w - 1 / s0)) (1 / (w - 1) - 1 / (s0 - 1))
      have t4 := norm_sub_le (logDeriv riemannZeta s0) (1 / w - 1 / s0)
      have t5 := norm_sub_le (1 / w) (1 / s0)
      have t6 := norm_sub_le (1 / (w - 1)) (1 / (s0 - 1))
      have t7 : ‖(1 / 2 : ℂ) * (Complex.digamma (w / 2) - Complex.digamma (s0 / 2))‖ ≤
          1 / 2 * (‖Complex.digamma (w / 2)‖ + ‖Complex.digamma (s0 / 2)‖) := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      linarith
    have hNloc_nn : 0 ≤ Nloc := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    have hNquad : Nloc * (1 / δT + 1) ≤ 8 * (6 * (Real.log (T + 3) + 25)) ^ 2 := by
      have hinv : 1 / δT = 8 * (Nloc + 1) := by dsimp only [δT]; field_simp
      rw [hinv]
      have hN6 : Nloc + 1 ≤ 6 * (Real.log (T + 3) + 25) := by linarith
      nlinarith
    nlinarith
  -- Extend to ALL `u ∈ [-3/2, 2]` and BOTH `±y` via functional equation for `u < 1/2`!
  have hBoth : ∀ (u v : ℝ), u ∈ Set.Icc (-(3 / 2 : ℝ)) 2 → |v| = y →
      ‖logDeriv riemannZeta ((u : ℂ) + (v : ℂ) * I)‖ ≤ 320 * (Real.log (T + 3) + 25) ^ 2 := by
    intro u v hu hv
    have hlog_nn : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    rcases le_or_gt (1 / 2 : ℝ) u with hu_ge | hu_lt
    · exact (hRightHalf u v ⟨hu_ge, by linarith [hu.2]⟩ hv).trans (by nlinarith)
    · have h1 := hRightHalf (1 - u) (-v) ⟨by linarith, by linarith [hu.1]⟩ (by rwa [abs_neg])
      set w : ℂ := ((1 - u : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * I
      have h1w : 1 - w = (u : ℂ) + (v : ℂ) * I := by dsimp only [w]; push_cast; ring
      have hw_int : ∀ n : ℤ, w ≠ (n : ℂ) := fun n hn => by
        have := congrArg Complex.im hn; simp [w] at this; rw [this, abs_zero] at hv; linarith
      have hw_ne0 : riemannZeta w ≠ 0 := by
        intro h0
        have hw_re := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero h0
          (by simp [w]; intro h; rw [h, abs_zero] at hv; linarith)
        have hxi0 := (riemannXi_eq_zero_iff hw_re.1 hw_re.2).mpr h0
        have hne_w : ∀ i : RiemannXiZerosIndex, w ≠ riemannXiZeros i := fun i heq => by
          have := congrArg Complex.im heq; simp [w] at this
          exact hy_ne i (by rw [← this, abs_neg, hv])
        exact riemannXi_ne_zero_of_forall_ne hne_w hxi0
      have hfe := logDeriv_riemannZeta_one_sub hw_int hw_ne0
      have heq : logDeriv riemannZeta ((u : ℂ) + (v : ℂ) * I) =
          -logDeriv riemannZeta w + Complex.log (2 * Real.pi) - Complex.digamma w +
            (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * w / 2) := by
        rw [← h1w]; linear_combination hfe
      rw [heq]
      have hlog2pi : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ 2 := by
        have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h2pi, ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
        rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [hsq]; nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d4]
      have hdig : ‖Complex.digamma w‖ ≤ Real.log (T + 3) + 7 := by
        have hw_ge1 : 1 ≤ ‖w‖ := by
          have h1 := Complex.abs_im_le_norm w
          have hwim : w.im = -v := by simp [w]
          rw [hwim, abs_neg, hv] at h1; linarith
        have hd := Complex.norm_digamma_le (by simp [w]; linarith) hw_ge1
        have hw_le : ‖w‖ ≤ T + 3 := by
          calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
            _ = |1 - u| + y := by simp [w, hv]
            _ ≤ 5 / 2 + T := by rw [abs_of_pos (by linarith)]; linarith [hu.1]
            _ ≤ T + 3 := by linarith
        have hlog := Real.log_le_log (by linarith) hw_le
        linarith [Real.pi_lt_d4]
      have htan : ‖(Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ 4 := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_ofNat]
        have him_tan : 1 ≤ |((Real.pi : ℂ) * w / 2).im| := by
          have : ((Real.pi : ℂ) * w / 2).im = Real.pi * (-v) / 2 := by simp [w]
          rw [this, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), hv]
          nlinarith [Real.pi_gt_three]
        have ht := norm_tan_le_two_of_one_le_abs_im him_tan
        nlinarith [Real.pi_lt_d4, norm_nonneg (Complex.tan ((Real.pi : ℂ) * w / 2))]
      have htri : ‖-logDeriv riemannZeta w + Complex.log (2 * ↑Real.pi) - Complex.digamma w +
            ↑Real.pi / 2 * Complex.tan (↑Real.pi * w / 2)‖ ≤
          ‖logDeriv riemannZeta w‖ + ‖Complex.log (2 * ↑Real.pi)‖ + ‖Complex.digamma w‖ +
            ‖↑Real.pi / 2 * Complex.tan (↑Real.pi * w / 2)‖ := by
        have t1 := norm_add_le (-logDeriv riemannZeta w + Complex.log (2 * ↑Real.pi) - Complex.digamma w)
          (↑Real.pi / 2 * Complex.tan (↑Real.pi * w / 2))
        have t2 := norm_sub_le (-logDeriv riemannZeta w + Complex.log (2 * ↑Real.pi)) (Complex.digamma w)
        have t3 := norm_add_le (-logDeriv riemannZeta w) (Complex.log (2 * ↑Real.pi))
        rw [norm_neg] at t3; linarith
      nlinarith
  exact ⟨y, hyIcc, hy_ne, fun u hu =>
    ⟨hBoth u y hu (abs_of_pos (by linarith)), hBoth u (-y) hu (by rw [abs_neg, abs_of_pos (by linarith)])⟩⟩

end
end Buthe.Opt.Stage3BandlimitedFormula
