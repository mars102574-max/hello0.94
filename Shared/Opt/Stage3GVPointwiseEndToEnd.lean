import Opt.Stage3GVPointwiseKernel
import Opt.Stage3BandlimitedEndToEnd

/-!
# End-to-End Real-Analysis Soundness for Pointwise-Coupled Stage-3 Local-Floor,
Degree-7 Bernstein Screening & Bidirectional Interval FFT
(`Opt/Stage3GVPointwiseEndToEnd.lean`)

Provides full Mathlib real-analysis proofs (ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`)
connecting `Opt/Stage3GVPointwiseKernel.lean` and the bidirectional interval-FFT algorithm to
`Opt/Stage3BandlimitedWeighted.lean` and `Opt/Stage3BandlimitedEndToEnd.lean`:

1. **Degree-7 Bernstein Polynomial Enclosure & Linear Interpolation Soundness**:
   - Non-negativity (`bern7Basis_nonneg`), partition of unity (`sum_bern7Basis_eq_one`), and
     convex-hull upper bound (`bern7_convex_le`) for the degree-7 Bernstein basis on `[0, 1]`.
   - Exact Lagrange(`-3..4`) → Bernstein(`0..7`) basis conversion (`bern7Interp_at_node`,
     `bern7Mat_row_sum`, `bern7Mat_row_l1_le`).
   - Inductive Rolle theorem (`exists_iteratedDeriv_eq_zero_of_roots`) yielding BOTH the linear
     remainder `D₂ h² / 8` (`linear_interp_error_le`) AND the degree-7 Bernstein Cauchy remainder
     `D₈ h⁸ (105/16)² / 8!` (`bern7_interp_error_le`, `bern7_noisy_upper_enclosure`).
   - Exact `k`-th derivative bounds for `-gvBoxSumM` and `+gvBoxSumm` (`gvBoxSum_iteratedDeriv_bound`).
2. **Bidirectional Complex-Ball Frequency-Binned FFT Soundness**:
   - Exact real-variable complex-exponential Taylor integral remainder (`norm_cexp_I_sub_taylor_le`):
     `‖e^{iθ} - ∑_{p < r} (iθ)^p / p!‖ ≤ |θ|^r / r!` for ALL `θ ∈ ℝ` and ALL `r ∈ ℕ`.
   - Single-complex-DFT bidirectional channel packing (`bidir_channel_packing_eq`):
     real/imag parts of one complex DFT simultaneously recover `2 Re(a z)` and `2 Re(b z)`.
   - Complete frequency-binned FFT soundness (`bidir_freq_binned_fft_sound`,
     `gvBoxSum_bidir_fft_sound`) when binning `γ_n = k_n Δω + δ_n / (halfM · h)` with `|δ_n| ≤ dmax`.
3. **Pure-`Nat` Local Static Floor & Two-Stage Screened Pointwise Checker Soundness**:
   - `localStaticFloorQ_sound`: certifies `localStaticFloorQ H uQ30 / 2^30 ≥ √(e^t) * (31416/10000/H + 5/H²)`.
   - `checkBernstein7Channel_sound` & `checkPointwiseLeaves_sound`: lifts `checkPointwiseScreenedLeaves`
     to continuous pointwise bounds across `[tGrid d 3, tGrid d (2^d - 4)]`.
   - Direct bridges `psiBoundOn_1e18_1e19_of_pointwiseScreenedLeaves_OAI_RH` and
     `psiBoundOn_1e18_1e19_topBands96_of_pointwiseScreenedLeaves_OAI_RH` into
     `Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_localFloor_OAI_RH` and
     `Stage3BandlimitedEndToEnd.psiBoundOn_1e18_1e19_topBands96_scaled_pointwise_OAI_RH`!
4. **Concrete Instantiated End-to-End Theorem on `(10¹⁸, 10¹⁹]`**:
   - `gvActive300_1e18_1e19_pointwise_localFloor_bound`: lifts `gvPointwise300_1e19_ok`
     (`1,024` grid points, `998` linear-screened + `19` Bernstein-7 refined cells!) to certify
     `√x * (b_+(2π/H) - 1) - gvBoxSumM ≤ 9238/10000` and
     `√x * (1 - b_-(2π/H)) + gvBoxSumm ≤ 9238/10000` for EVERY real `x ∈ (10¹⁸, 10¹⁹]`!
-/

namespace Buthe.Opt.Stage3GVPointwiseEndToEnd

open Complex Real Buthe
open Buthe.StageTwo Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3EndToEndKernel Buthe.Opt.Stage3BandlimitedKernel
open Buthe.Opt.Stage3BandlimitedEndToEnd Buthe.Opt.Stage3GVPointwiseKernel
open Buthe.Opt.OneShotZeroBracket
open scoped Real

noncomputable section

private abbrev Q30R' : ℝ := (2 : ℝ) ^ 30
private def b30CVal (x : ℕ) : ℝ := ((x : ℝ) - (B_C30 : ℝ)) / Q30R'
private def b30RVal (x : ℕ) : ℝ := ((x : ℝ) - (B_ROT : ℝ)) / Q30R'
private def b30CC (z : ℕ × ℕ) : ℂ := ⟨b30CVal z.1, b30CVal z.2⟩
private def b30RC (z : ℕ × ℕ) : ℂ := ⟨b30RVal z.1, b30RVal z.2⟩

private lemma exp_bound_small5 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
  have h := Real.exp_bound hx (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have hfac3 : (3 : ℕ).factorial = 6 := by decide
  have hfac4 : (4 : ℕ).factorial = 24 := by decide
  have hfac5 : (5 : ℕ).factorial = 120 := by decide
  rw [hfac3, hfac4, hfac5] at h
  norm_num at h
  exact h.trans_eq (by ring)

/-! ### 1. Degree-7 Bernstein Basis, Inductive Rolle Theorem & Interpolation Enclosures -/

/-- Elementary 8-tuple indexed by `Fin 8` (avoids `Matrix.vecCons` simp overhead). -/
def vec8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Fin 8 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6
  | ⟨7, _⟩ => a7

/-- Degree-7 Bernstein basis polynomial `b_{7,k}(u) = C(7, k) u^k (1 - u)^(7 - k)`. -/
def bern7Basis (k : Fin 8) (u : ℝ) : ℝ :=
  (Nat.choose 7 k.1 : ℝ) * u ^ k.1 * (1 - u) ^ (7 - k.1)

private lemma bern7Basis_0 (u : ℝ) : bern7Basis 0 u = (1 - u) ^ 7 := by simp [bern7Basis]
private lemma bern7Basis_1 (u : ℝ) : bern7Basis 1 u = 7 * u * (1 - u) ^ 6 := by simp [bern7Basis]
private lemma bern7Basis_2 (u : ℝ) : bern7Basis 2 u = 21 * u ^ 2 * (1 - u) ^ 5 := by
  unfold bern7Basis; rw [show Nat.choose 7 (2 : Fin 8).1 = 21 by decide]; simp
private lemma bern7Basis_3 (u : ℝ) : bern7Basis 3 u = 35 * u ^ 3 * (1 - u) ^ 4 := by
  unfold bern7Basis; rw [show Nat.choose 7 (3 : Fin 8).1 = 35 by decide]; simp
private lemma bern7Basis_4 (u : ℝ) : bern7Basis 4 u = 35 * u ^ 4 * (1 - u) ^ 3 := by
  unfold bern7Basis; rw [show Nat.choose 7 (4 : Fin 8).1 = 35 by decide]; simp
private lemma bern7Basis_5 (u : ℝ) : bern7Basis 5 u = 21 * u ^ 5 * (1 - u) ^ 2 := by
  unfold bern7Basis; rw [show Nat.choose 7 (5 : Fin 8).1 = 21 by decide]; simp
private lemma bern7Basis_6 (u : ℝ) : bern7Basis 6 u = 7 * u ^ 6 * (1 - u) := by
  unfold bern7Basis; rw [show Nat.choose 7 (6 : Fin 8).1 = 7 by decide]; simp
private lemma bern7Basis_7 (u : ℝ) : bern7Basis 7 u = u ^ 7 := by simp [bern7Basis]

/-- Non-negativity of every degree-7 Bernstein basis function on `[0, 1]`. -/
theorem bern7Basis_nonneg (k : Fin 8) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ bern7Basis k u := by
  unfold bern7Basis
  have h1u : 0 ≤ 1 - u := by linarith
  positivity

/-- Partition of unity: `∑_{k=0}^7 C(7, k) u^k (1 - u)^(7 - k) = 1`. -/
theorem sum_bern7Basis_eq_one (u : ℝ) :
    ∑ k : Fin 8, bern7Basis k u = 1 := by
  rw [Fin.sum_univ_eight, bern7Basis_0, bern7Basis_1, bern7Basis_2, bern7Basis_3,
    bern7Basis_4, bern7Basis_5, bern7Basis_6, bern7Basis_7]
  ring

/-- Convex-hull upper bound for any degree-7 Bernstein polynomial on `[0, 1]`. -/
theorem bern7_convex_le {B : Fin 8 → ℝ} {M u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hB : ∀ k : Fin 8, B k ≤ M) :
    ∑ k : Fin 8, B k * bern7Basis k u ≤ M := by
  calc ∑ k : Fin 8, B k * bern7Basis k u
      ≤ ∑ k : Fin 8, M * bern7Basis k u :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hB k) (bern7Basis_nonneg k hu0 hu1)
    _ = M * ∑ k : Fin 8, bern7Basis k u := (Finset.mul_sum ..).symm
    _ = M := by rw [sum_bern7Basis_eq_one, mul_one]

/-- Exact rational Lagrange(`-3..4`) → Bernstein(`0..7`) conversion matrix (denominator `529,200`). -/
def bern7MatInt : Fin 8 → Fin 8 → ℤ
  | ⟨0, _⟩ => vec8 0 0 0 529200 0 0 0 0
  | ⟨1, _⟩ => vec8 (-720) 7560 (-45360) 510300 75600 (-22680) 5040 (-540)
  | ⟨2, _⟩ => vec8 (-1300) 13230 (-71820) 457100 170100 (-47250) 10220 (-1080)
  | ⟨3, _⟩ => vec8 (-1572) 15519 (-78372) 374745 274260 (-68103) 14196 (-1473)
  | ⟨4, _⟩ => vec8 (-1473) 14196 (-68103) 274260 374745 (-78372) 15519 (-1572)
  | ⟨5, _⟩ => vec8 (-1080) 10220 (-47250) 170100 457100 (-71820) 13230 (-1300)
  | ⟨6, _⟩ => vec8 (-540) 5040 (-22680) 75600 510300 (-45360) 7560 (-720)
  | ⟨7, _⟩ => vec8 0 0 0 0 529200 0 0 0

def bern7Mat (k i : Fin 8) : ℝ := (bern7MatInt k i : ℝ) / (529200 : ℝ)

def bern7Coeff (y : Fin 8 → ℝ) (k : Fin 8) : ℝ :=
  ∑ i : Fin 8, bern7Mat k i * y i

def bern7Interp (y : Fin 8 → ℝ) (u : ℝ) : ℝ :=
  ∑ k : Fin 8, bern7Coeff y k * bern7Basis k u

theorem bern7Mat_row_sum (k : Fin 8) :
    ∑ i : Fin 8, bern7Mat k i = 1 := by
  fin_cases k <;> simp [bern7Mat, bern7MatInt, vec8, Fin.sum_univ_eight] <;> norm_num

theorem bern7Mat_row_l1_le (k : Fin 8) :
    ∑ i : Fin 8, |bern7Mat k i| ≤ 8 / 5 := by
  fin_cases k <;> simp [bern7Mat, bern7MatInt, vec8, Fin.sum_univ_eight] <;> norm_num

theorem bern7Coeff_sub_le {y yHat : Fin 8 → ℝ} {eps : ℝ}
    (h : ∀ i : Fin 8, |yHat i - y i| ≤ eps) (k : Fin 8) :
    |bern7Coeff yHat k - bern7Coeff y k| ≤ (8 / 5) * eps := by
  have heps : 0 ≤ eps := le_trans (abs_nonneg _) (h 0)
  have hdiff : bern7Coeff yHat k - bern7Coeff y k =
      ∑ i : Fin 8, bern7Mat k i * (yHat i - y i) := by
    unfold bern7Coeff
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin 8, bern7Mat k i * (yHat i - y i)|
      ≤ ∑ i : Fin 8, |bern7Mat k i * (yHat i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 8, |bern7Mat k i| * |yHat i - y i| :=
        Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : Fin 8, |bern7Mat k i| * eps :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = (∑ i : Fin 8, |bern7Mat k i|) * eps := (Finset.sum_mul ..).symm
    _ ≤ (8 / 5) * eps := mul_le_mul_of_nonneg_right (bern7Mat_row_l1_le k) heps

private def bern7RowDotInt (i j : Fin 8) : ℤ :=
  let t : ℤ := (i.1 : ℤ) - 3
  let s : ℤ := 4 - (i.1 : ℤ)
  bern7MatInt 0 j * s ^ 7 +
  bern7MatInt 1 j * (7 * t * s ^ 6) +
  bern7MatInt 2 j * (21 * t ^ 2 * s ^ 5) +
  bern7MatInt 3 j * (35 * t ^ 3 * s ^ 4) +
  bern7MatInt 4 j * (35 * t ^ 4 * s ^ 3) +
  bern7MatInt 5 j * (21 * t ^ 5 * s ^ 2) +
  bern7MatInt 6 j * (7 * t ^ 6 * s) +
  bern7MatInt 7 j * t ^ 7

private lemma bern7RowDotInt_eq : ∀ i j : Fin 8,
    bern7RowDotInt i j = if j = i then 529200 else 0 := by
  decide

/-- Exact interpolation property at all 8 stencil nodes `-3, -2, -1, 0, 1, 2, 3, 4`. -/
theorem bern7Interp_at_node (y : Fin 8 → ℝ) (i : Fin 8) :
    bern7Interp y ((i.1 : ℝ) - 3) = y i := by
  have hsum : ∀ (u : ℝ), bern7Interp y u =
      ∑ j : Fin 8, (∑ k : Fin 8, bern7Mat k j * bern7Basis k u) * y j := by
    intro u
    unfold bern7Interp bern7Coeff
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have hkr : ∀ (j : Fin 8), ∑ k : Fin 8, bern7Mat k j * bern7Basis k ((i.1 : ℝ) - 3) =
      if j = i then 1 else 0 := by
    intro j
    have hint : (bern7RowDotInt i j : ℝ) = if j = i then (529200 : ℝ) else 0 := by
      rw [bern7RowDotInt_eq i j]; split_ifs <;> norm_num
    have hsum_eq : ∑ k : Fin 8, bern7Mat k j * bern7Basis k ((i.1 : ℝ) - 3) =
        (bern7RowDotInt i j : ℝ) / (529200 : ℝ) := by
      rw [Fin.sum_univ_eight, bern7Basis_0, bern7Basis_1, bern7Basis_2, bern7Basis_3,
        bern7Basis_4, bern7Basis_5, bern7Basis_6, bern7Basis_7]
      simp only [bern7Mat, bern7RowDotInt]
      push_cast
      ring
    rw [hsum_eq, hint]
    split_ifs <;> norm_num
  simp only [hkr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma contDiff_bern7Basis (k : Fin 8) : ContDiff ℝ ⊤ (bern7Basis k) := by
  unfold bern7Basis
  fun_prop

private lemma contDiff_bern7Interp (y : Fin 8 → ℝ) : ContDiff ℝ ⊤ (bern7Interp y) := by
  unfold bern7Interp
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_bern7Basis k)

private lemma iteratedDeriv_eight_const_mul_pow {k : ℕ} (hk : k < 8) (c x : ℝ) :
    iteratedDeriv 8 (fun u : ℝ => c * u ^ k) x = 0 := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hk]
  simp

private lemma iteratedDeriv_eight_bern7Basis (k : Fin 8) (u : ℝ) :
    iteratedDeriv 8 (bern7Basis k) u = 0 := by
  have hpoly : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ),
      iteratedDeriv 8 (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 +
        c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6 + c7 * t ^ 7) u = 0 := by
    intro c0 c1 c2 c3 c4 c5 c6 c7
    have hcd : ∀ m : ℕ, ∀ c : ℝ, ContDiffAt ℝ 8 (fun t : ℝ => c * t ^ m) u :=
      fun m c => ((contDiff_const.mul (contDiff_id.pow m)).of_le le_top).contDiffAt
    have hstep : ∀ {f g : ℝ → ℝ}, ContDiffAt ℝ 8 f u → ContDiffAt ℝ 8 g u →
        iteratedDeriv 8 f u = 0 → iteratedDeriv 8 g u = 0 →
        iteratedDeriv 8 (fun t => f t + g t) u = 0 := by
      intro f g hf hg hf0 hg0
      rw [iteratedDeriv_fun_add hf hg, hf0, hg0, add_zero]
    have h0 : iteratedDeriv 8 (fun _ : ℝ => c0) u = 0 := by
      simpa using iteratedDeriv_eight_const_mul_pow (k := 0) (by omega) c0 u
    have h1 : iteratedDeriv 8 (fun t : ℝ => c1 * t) u = 0 := by
      simpa using iteratedDeriv_eight_const_mul_pow (k := 1) (by omega) c1 u
    have h2 := iteratedDeriv_eight_const_mul_pow (k := 2) (by omega) c2 u
    have h3 := iteratedDeriv_eight_const_mul_pow (k := 3) (by omega) c3 u
    have h4 := iteratedDeriv_eight_const_mul_pow (k := 4) (by omega) c4 u
    have h5 := iteratedDeriv_eight_const_mul_pow (k := 5) (by omega) c5 u
    have h6 := iteratedDeriv_eight_const_mul_pow (k := 6) (by omega) c6 u
    have h7 := iteratedDeriv_eight_const_mul_pow (k := 7) (by omega) c7 u
    have s1 := hstep contDiffAt_const (by simpa using hcd 1 c1) h0 h1
    have s2 := hstep (contDiffAt_const.add (by simpa using hcd 1 c1)) (hcd 2 c2) s1 h2
    have s3 := hstep ((contDiffAt_const.add (by simpa using hcd 1 c1)).add (hcd 2 c2)) (hcd 3 c3) s2 h3
    have s4 := hstep (((contDiffAt_const.add (by simpa using hcd 1 c1)).add (hcd 2 c2)).add (hcd 3 c3))
      (hcd 4 c4) s3 h4
    have s5 := hstep ((((contDiffAt_const.add (by simpa using hcd 1 c1)).add (hcd 2 c2)).add (hcd 3 c3)).add (hcd 4 c4))
      (hcd 5 c5) s4 h5
    have s6 := hstep (((((contDiffAt_const.add (by simpa using hcd 1 c1)).add (hcd 2 c2)).add (hcd 3 c3)).add (hcd 4 c4)).add (hcd 5 c5))
      (hcd 6 c6) s5 h6
    exact hstep ((((((contDiffAt_const.add (by simpa using hcd 1 c1)).add (hcd 2 c2)).add (hcd 3 c3)).add (hcd 4 c4)).add (hcd 5 c5)).add (hcd 6 c6))
      (hcd 7 c7) s6 h7
  match k with
  | ⟨0, _⟩ =>
    have : bern7Basis ⟨0, by omega⟩ = fun t => 1 + (-7) * t + 21 * t ^ 2 + (-35) * t ^ 3 +
        35 * t ^ 4 + (-21) * t ^ 5 + 7 * t ^ 6 + (-1) * t ^ 7 := by
      ext t; change bern7Basis 0 t = _; rw [bern7Basis_0]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _
  | ⟨1, _⟩ =>
    have : bern7Basis ⟨1, by omega⟩ = fun t => 0 + 7 * t + (-42) * t ^ 2 + 105 * t ^ 3 +
        (-140) * t ^ 4 + 105 * t ^ 5 + (-42) * t ^ 6 + 7 * t ^ 7 := by
      ext t; change bern7Basis 1 t = _; rw [bern7Basis_1]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _
  | ⟨2, _⟩ =>
    have : bern7Basis ⟨2, by omega⟩ = fun t => 0 + 0 * t + 21 * t ^ 2 + (-105) * t ^ 3 +
        210 * t ^ 4 + (-210) * t ^ 5 + 105 * t ^ 6 + (-21) * t ^ 7 := by
      ext t; change bern7Basis 2 t = _; rw [bern7Basis_2]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _
  | ⟨3, _⟩ =>
    have : bern7Basis ⟨3, by omega⟩ = fun t => 0 + 0 * t + 0 * t ^ 2 + 35 * t ^ 3 +
        (-140) * t ^ 4 + 210 * t ^ 5 + (-140) * t ^ 6 + 35 * t ^ 7 := by
      ext t; change bern7Basis 3 t = _; rw [bern7Basis_3]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _
  | ⟨4, _⟩ =>
    have : bern7Basis ⟨4, by omega⟩ = fun t => 0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 +
        35 * t ^ 4 + (-105) * t ^ 5 + 105 * t ^ 6 + (-35) * t ^ 7 := by
      ext t; change bern7Basis 4 t = _; rw [bern7Basis_4]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _
  | ⟨5, _⟩ =>
    have : bern7Basis ⟨5, by omega⟩ = fun t => 0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 +
        0 * t ^ 4 + 21 * t ^ 5 + (-42) * t ^ 6 + 21 * t ^ 7 := by
      ext t; change bern7Basis 5 t = _; rw [bern7Basis_5]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _
  | ⟨6, _⟩ =>
    have : bern7Basis ⟨6, by omega⟩ = fun t => 0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 +
        0 * t ^ 4 + 0 * t ^ 5 + 7 * t ^ 6 + (-7) * t ^ 7 := by
      ext t; change bern7Basis 6 t = _; rw [bern7Basis_6]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _
  | ⟨7, _⟩ =>
    have : bern7Basis ⟨7, by omega⟩ = fun t => 0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 +
        0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6 + 1 * t ^ 7 := by
      ext t; change bern7Basis 7 t = _; rw [bern7Basis_7]; ring
    rw [this]; exact hpoly _ _ _ _ _ _ _ _

private lemma iteratedDeriv_eight_bern7Interp (y : Fin 8 → ℝ) (u : ℝ) :
    iteratedDeriv 8 (bern7Interp y) u = 0 := by
  have hsum : ∀ (S : Finset (Fin 8)),
      iteratedDeriv 8 (fun t => ∑ k ∈ S, bern7Coeff y k * bern7Basis k t) u = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simp
    | @insert k s hk ih =>
      have hfun : (fun t => ∑ j ∈ insert k s, bern7Coeff y j * bern7Basis j t) =
          fun t => bern7Coeff y k * bern7Basis k t + ∑ j ∈ s, bern7Coeff y j * bern7Basis j t := by
        ext t; exact Finset.sum_insert hk
      rw [hfun]
      have hcd1 : ContDiffAt ℝ 8 (fun t => bern7Coeff y k * bern7Basis k t) u :=
        ((contDiff_const.mul (contDiff_bern7Basis k)).of_le le_top).contDiffAt
      have hcd2 : ContDiffAt ℝ 8 (fun t => ∑ j ∈ s, bern7Coeff y j * bern7Basis j t) u :=
        ((ContDiff.sum fun j _ => contDiff_const.mul (contDiff_bern7Basis j)).of_le le_top).contDiffAt
      rw [iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field,
        iteratedDeriv_eight_bern7Basis, mul_zero, ih, add_zero]
  exact hsum Finset.univ

/-- Nodal polynomial `ω₈(u) = (u + 3)(u + 2)(u + 1) u (u - 1)(u - 2)(u - 3)(u - 4)`. -/
def bern7NodePoly (u : ℝ) : ℝ :=
  (u + 3) * (u + 2) * (u + 1) * u * (u - 1) * (u - 2) * (u - 3) * (u - 4)

private lemma bern7NodePoly_at_node (i : Fin 8) :
    bern7NodePoly ((i.1 : ℝ) - 3) = 0 := by
  fin_cases i <;> simp [bern7NodePoly] <;> norm_num

/-- Sharp uniform bound `|ω₈(u)| ≤ (105 / 16)²` on `[0, 1]` by symmetric pairing around `u = 1/2`. -/
theorem abs_bern7NodePoly_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |bern7NodePoly u| ≤ (105 / 16 : ℝ) ^ 2 := by
  set v : ℝ := u - 1 / 2
  have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
  have hv2_le : v ^ 2 ≤ 1 / 4 := by
    have h1 : -(1 / 2 : ℝ) ≤ v := by dsimp only [v]; linarith
    have h2 : v ≤ 1 / 2 := by dsimp only [v]; linarith
    nlinarith
  have hfac : bern7NodePoly u =
      (1 / 4 - v ^ 2) * (9 / 4 - v ^ 2) * (25 / 4 - v ^ 2) * (49 / 4 - v ^ 2) := by
    unfold bern7NodePoly; dsimp only [v]; ring
  have hnn : 0 ≤ (1 / 4 - v ^ 2) * (9 / 4 - v ^ 2) * (25 / 4 - v ^ 2) * (49 / 4 - v ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [hfac, abs_of_nonneg hnn]
  have p1 : (1 / 4 - v ^ 2) * (9 / 4 - v ^ 2) ≤ (1 / 4) * (9 / 4) := by nlinarith
  have p2 : (25 / 4 - v ^ 2) * (49 / 4 - v ^ 2) ≤ (25 / 4) * (49 / 4) := by nlinarith
  have hmul := mul_le_mul p1 p2 (by nlinarith) (by norm_num)
  linarith [hmul, (show (1 / 4 : ℝ) * (9 / 4) * ((25 / 4) * (49 / 4)) = (105 / 16 : ℝ) ^ 2 by norm_num)]

private lemma iteratedDeriv_eight_bern7NodePoly (u : ℝ) :
    iteratedDeriv 8 bern7NodePoly u = 40320 := by
  have hexp : bern7NodePoly = fun t : ℝ =>
      t ^ 8 + ((-4) * t ^ 7 + ((-14) * t ^ 6 + (56 * t ^ 5 +
        (49 * t ^ 4 + ((-196) * t ^ 3 + ((-36) * t ^ 2 + 144 * t)))))) := by
    ext t; unfold bern7NodePoly; ring
  rw [hexp]
  have hcd : ∀ m : ℕ, ∀ c : ℝ, ContDiffAt ℝ 8 (fun t : ℝ => c * t ^ m) u :=
    fun m c => ((contDiff_const.mul (contDiff_id.pow m)).of_le le_top).contDiffAt
  have hcd8 : ContDiffAt ℝ 8 (fun t : ℝ => t ^ 8) u :=
    ((contDiff_id.pow 8).of_le le_top).contDiffAt
  have hstep : ∀ {f g : ℝ → ℝ}, ContDiffAt ℝ 8 f u → ContDiffAt ℝ 8 g u →
      iteratedDeriv 8 f u = 0 → iteratedDeriv 8 g u = 0 →
      iteratedDeriv 8 (fun t => f t + g t) u = 0 := by
    intro f g hf hg hf0 hg0
    rw [iteratedDeriv_fun_add hf hg, hf0, hg0, add_zero]
  have h1 : iteratedDeriv 8 (fun t : ℝ => (144 : ℝ) * t) u = 0 := by
    simpa using iteratedDeriv_eight_const_mul_pow (k := 1) (by omega) 144 u
  have h2 := iteratedDeriv_eight_const_mul_pow (k := 2) (by omega) (-36) u
  have h3 := iteratedDeriv_eight_const_mul_pow (k := 3) (by omega) (-196) u
  have h4 := iteratedDeriv_eight_const_mul_pow (k := 4) (by omega) 49 u
  have h5 := iteratedDeriv_eight_const_mul_pow (k := 5) (by omega) 56 u
  have h6 := iteratedDeriv_eight_const_mul_pow (k := 6) (by omega) (-14) u
  have h7 := iteratedDeriv_eight_const_mul_pow (k := 7) (by omega) (-4) u
  have c1 : ContDiffAt ℝ 8 (fun t : ℝ => (144 : ℝ) * t) u := by simpa using hcd 1 144
  have s2 := hstep (hcd 2 (-36)) c1 h2 h1
  have s3 := hstep (hcd 3 (-196)) ((hcd 2 (-36)).add c1) h3 s2
  have s4 := hstep (hcd 4 49) ((hcd 3 (-196)).add ((hcd 2 (-36)).add c1)) h4 s3
  have s5 := hstep (hcd 5 56) ((hcd 4 49).add ((hcd 3 (-196)).add ((hcd 2 (-36)).add c1))) h5 s4
  have s6 := hstep (hcd 6 (-14)) ((hcd 5 56).add ((hcd 4 49).add ((hcd 3 (-196)).add ((hcd 2 (-36)).add c1)))) h6 s5
  have s7 := hstep (hcd 7 (-4)) ((hcd 6 (-14)).add ((hcd 5 56).add ((hcd 4 49).add ((hcd 3 (-196)).add ((hcd 2 (-36)).add c1))))) h7 s6
  have c7 : ContDiffAt ℝ 8 (fun t : ℝ => (-4) * t ^ 7 + ((-14) * t ^ 6 + (56 * t ^ 5 +
      (49 * t ^ 4 + ((-196) * t ^ 3 + ((-36) * t ^ 2 + 144 * t)))))) u :=
    (hcd 7 (-4)).add ((hcd 6 (-14)).add ((hcd 5 56).add ((hcd 4 49).add ((hcd 3 (-196)).add ((hcd 2 (-36)).add c1)))))
  rw [iteratedDeriv_fun_add hcd8 c7, s7, add_zero, iteratedDeriv_pow]
  have hd : (8 : ℕ).descFactorial 8 = 40320 := by decide
  rw [hd]
  norm_num

/-- **Inductive Rolle's Theorem**: if `g` is `C^n` and vanishes at `n + 1` strictly increasing
    points `pts 0 < pts 1 < ... < pts n`, then `iteratedDeriv n g ξ = 0` for some
    `ξ ∈ [pts 0, pts n]`. -/
theorem exists_iteratedDeriv_eq_zero_of_roots :
    ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ n g →
      ∀ (pts : Fin (n + 1) → ℝ), StrictMono pts → (∀ i, g (pts i) = 0) →
        ∃ ξ ∈ Set.Icc (pts 0) (pts (Fin.last n)), iteratedDeriv n g ξ = 0 := by
  intro n
  induction n with
  | zero =>
    intro g _ pts _ h0
    exact ⟨pts 0, ⟨le_rfl, le_rfl⟩, by simpa [iteratedDeriv_zero] using h0 0⟩
  | succ n ih =>
    intro g hg pts hmono hroots
    have hcont : Continuous g := hg.continuous
    have hex : ∀ j : Fin (n + 1), ∃ c ∈ Set.Ioo (pts j.castSucc) (pts j.succ), deriv g c = 0 :=
      fun j => exists_deriv_eq_zero (hmono (Fin.castSucc_lt_succ (i := j))) hcont.continuousOn
        (by rw [hroots, hroots])
    choose η hη_mem hη_zero using hex
    have hη_mono : StrictMono η := by
      intro i j hij
      have h1 : η i < pts i.succ := (hη_mem i).2
      have h2 : pts i.succ ≤ pts j.castSucc := hmono.monotone (by
        show (i.1 + 1 : ℕ) ≤ j.1; exact hij)
      have h3 : pts j.castSucc < η j := (hη_mem j).1
      linarith
    have hderiv_cd : ContDiff ℝ n (deriv g) := by
      have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g := by simpa using hg
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := ih (deriv g) hderiv_cd η hη_mono hη_zero
    refine ⟨ξ, ?_, ?_⟩
    · have hlo : pts 0 < η 0 := (hη_mem 0).1
      have hhi : η (Fin.last n) < pts (Fin.last (n + 1)) := by
        simpa [Fin.succ_last] using (hη_mem (Fin.last n)).2
      exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
    · rw [iteratedDeriv_succ']; exact hξ_zero

private lemma iteratedDeriv_comp_affine {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (t0 h u : ℝ) :
    iteratedDeriv n (fun s => f (t0 + h * s)) u = h ^ n * iteratedDeriv n f (t0 + h * u) := by
  have hcomp : (fun s => f (t0 + h * s)) = fun s => (fun z => f (t0 + z)) (h * s) := rfl
  have hshift : ContDiff ℝ n (fun z => f (t0 + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [hcomp, congrFun (iteratedDeriv_comp_const_mul hshift h) u]
  congr 1
  exact congrFun (iteratedDeriv_comp_const_add n f t0) (h * u)

/-- **Linear Interpolation Error Bound (`D₂ h² / 8`)** on `[t0, t0 + h]` via 2-step Rolle. -/
theorem linear_interp_error_le {f : ℝ → ℝ} {t0 h D2 u : ℝ}
    (hf : ContDiff ℝ 2 f) (hh : 0 < h)
    (hD2 : ∀ t ∈ Set.Icc t0 (t0 + h), |iteratedDeriv 2 f t| ≤ D2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |f (t0 + u * h) - ((1 - u) * f t0 + u * f (t0 + h))| ≤ D2 * h ^ 2 / 8 := by
  have hD2_nn : 0 ≤ D2 := le_trans (abs_nonneg _) (hD2 t0 ⟨le_rfl, by linarith⟩)
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp; positivity
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · simp; positivity
  set L : ℝ → ℝ := fun s => (1 - s) * f t0 + s * f (t0 + h)
  set C : ℝ := (f (t0 + u * h) - L u) / (u * (u - 1))
  have hu_ne : u * (u - 1) ≠ 0 := mul_ne_zero hu_pos.ne' (by linarith)
  let g : ℝ → ℝ := fun s => f (t0 + h * s) - L s - C * (s * (s - 1))
  have hg_cd : ContDiff ℝ 2 g := by
    have h1 : ContDiff ℝ 2 (fun s => f (t0 + h * s)) := hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h2 : ContDiff ℝ 2 L := ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
    have h3 : ContDiff ℝ 2 (fun s => C * (s * (s - 1))) := contDiff_const.mul (contDiff_id.mul (contDiff_id.sub contDiff_const))
    exact (h1.sub h2).sub h3
  let pts : Fin 3 → ℝ
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => u | ⟨2, _⟩ => 1
  have hmono : StrictMono pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;> linarith
  have hroots : ∀ i : Fin 3, g (pts i) = 0 := by
    intro i; match i with
    | ⟨0, _⟩ => simp [pts, g, L]
    | ⟨1, _⟩ =>
      dsimp only [pts, g, C]
      rw [mul_comm h u]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hu_ne).symm
    | ⟨2, _⟩ => simp [pts, g, L]
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_roots 2 g hg_cd pts hmono hroots
  have hξ_lo : 0 ≤ ξ := by simpa [pts] using hξ_mem.1
  have hξ_hi : ξ ≤ 1 := by simpa [pts] using hξ_mem.2
  have hL2 : iteratedDeriv 2 L ξ = 0 := by
    have hEq : L = fun s => f t0 + (f (t0 + h) - f t0) * s := by ext s; dsimp only [L]; ring
    rw [hEq, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]
    have h1 : iteratedDeriv 2 (fun s : ℝ => s) ξ = 0 := by
      simpa using (show iteratedDeriv 2 (fun s : ℝ => s ^ 1) ξ = 0 by rw [iteratedDeriv_pow]; simp)
    rw [h1, mul_zero]
  have hQ2 : iteratedDeriv 2 (fun s : ℝ => s * (s - 1)) ξ = 2 := by
    have hEq : (fun s : ℝ => s * (s - 1)) = fun s => s ^ 2 + (-1) * s := by ext s; ring
    rw [hEq, iteratedDeriv_fun_add ((contDiff_id.pow 2).of_le le_top).contDiffAt
      ((contDiff_const.mul contDiff_id).of_le le_top).contDiffAt, iteratedDeriv_pow,
      iteratedDeriv_const_mul_field]
    have h1 : iteratedDeriv 2 (fun s : ℝ => s ^ 1) ξ = 0 := by rw [iteratedDeriv_pow]; simp
    have hd : (2 : ℕ).descFactorial 2 = 2 := by decide
    simp only [pow_one] at h1
    rw [h1, hd]; norm_num
  have hg2 : iteratedDeriv 2 g ξ = h ^ 2 * iteratedDeriv 2 f (t0 + h * ξ) - C * 2 := by
    dsimp only [g]
    have h1 : ContDiffAt ℝ 2 (fun s => f (t0 + h * s)) ξ :=
      (hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
    have h2 : ContDiffAt ℝ 2 L ξ :=
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)).contDiffAt
    have h3 : ContDiffAt ℝ 2 (fun s => C * (s * (s - 1))) ξ :=
      (contDiff_const.mul (contDiff_id.mul (contDiff_id.sub contDiff_const))).contDiffAt
    rw [iteratedDeriv_fun_sub (h1.sub h2) h3, iteratedDeriv_fun_sub h1 h2,
      iteratedDeriv_comp_affine hf t0 h ξ, hL2, sub_zero,
      iteratedDeriv_const_mul_field, hQ2]
  rw [hg2] at hξ_zero
  have hC_eq : C = h ^ 2 * iteratedDeriv 2 f (t0 + h * ξ) / 2 := by linarith
  have hdiff_eq : f (t0 + u * h) - L u = C * (u * (u - 1)) := by
    dsimp only [C]; exact (div_mul_cancel₀ _ hu_ne).symm
  have hu_prod : |u * (u - 1)| ≤ 1 / 4 := by
    have hneg : u * (u - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith)
    rw [abs_of_nonpos hneg]
    nlinarith [sq_nonneg (u - 1 / 2)]
  have hξ_in : t0 + h * ξ ∈ Set.Icc t0 (t0 + h) := ⟨by nlinarith, by nlinarith⟩
  have hDξ := hD2 (t0 + h * ξ) hξ_in
  rw [hdiff_eq, hC_eq, abs_mul, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hh), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc h ^ 2 * |iteratedDeriv 2 f (t0 + h * ξ)| / 2 * |u * (u - 1)|
      ≤ (h ^ 2 * D2 / 2) * (1 / 4) :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDξ (sq_nonneg h)) (by norm_num))
          hu_prod (abs_nonneg _) (by positivity)
    _ = D2 * h ^ 2 / 8 := by ring

/-- **Noisy Linear Coarse Upper Enclosure** on `[t0, t0 + h]`. -/
theorem linear_noisy_upper_enclosure {f : ℝ → ℝ} {t0 h D2 eps va vb : ℝ}
    (hf : ContDiff ℝ 2 f) (hh : 0 < h)
    (hD2 : ∀ t ∈ Set.Icc t0 (t0 + h), |iteratedDeriv 2 f t| ≤ D2)
    (ha : |va - f t0| ≤ eps) (hb : |vb - f (t0 + h)| ≤ eps) :
    ∀ t ∈ Set.Icc t0 (t0 + h), f t ≤ max va vb + eps + D2 * h ^ 2 / 8 := by
  intro t ⟨ht0, hth⟩
  set u : ℝ := (t - t0) / h
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hh.le
  have hu1 : u ≤ 1 := (div_le_one hh).mpr (by linarith)
  have ht_eq : t0 + u * h = t := by dsimp only [u]; field_simp [hh.ne']; ring
  have herr := (abs_le.mp (linear_interp_error_le hf hh hD2 hu0 hu1)).2
  rw [ht_eq] at herr
  have hfa : f t0 ≤ max va vb + eps := by
    have := (abs_le.mp ha).1; have := le_max_left va vb; linarith
  have hfb : f (t0 + h) ≤ max va vb + eps := by
    have := (abs_le.mp hb).1; have := le_max_right va vb; linarith
  have hconv : (1 - u) * f t0 + u * f (t0 + h) ≤ max va vb + eps := by
    have h1 := mul_le_mul_of_nonneg_left hfa (by linarith : 0 ≤ 1 - u)
    have h2 := mul_le_mul_of_nonneg_left hfb hu0
    linarith
  linarith

/-- **Degree-7 Bernstein Interpolation Error Bound (`D₈ h⁸ (105/16)² / 40320`)** on `[t0, t0 + h]`
    via 8-step Rolle's theorem on the 9 distinct roots `{-3, -2, -1, 0, u, 1, 2, 3, 4}`. -/
theorem bern7_interp_error_le {f : ℝ → ℝ} {t0 h D8 u : ℝ}
    (hf : ContDiff ℝ 8 f) (hh : 0 < h)
    (hD8 : ∀ t ∈ Set.Icc (t0 - 3 * h) (t0 + 4 * h), |iteratedDeriv 8 f t| ≤ D8)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let y : Fin 8 → ℝ := fun i => f (t0 + ((i.1 : ℝ) - 3) * h)
    |f (t0 + u * h) - bern7Interp y u| ≤ D8 * h ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 := by
  intro y
  have hD8_nn : 0 ≤ D8 := le_trans (abs_nonneg _) (hD8 t0 ⟨by linarith, by linarith⟩)
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · have h3 : bern7Interp y 0 = f t0 := by
      have := bern7Interp_at_node y 3
      dsimp only [y] at this; norm_num at this; exact this
    simp only [zero_mul, add_zero, h3, sub_self, abs_zero]
    positivity
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · have h4 : bern7Interp y 1 = f (t0 + h) := by
      have := bern7Interp_at_node y 4
      dsimp only [y] at this; norm_num at this; exact this
    simp only [one_mul, h4, sub_self, abs_zero]
    positivity
  have hω_ne : bern7NodePoly u ≠ 0 := by
    unfold bern7NodePoly
    repeat apply mul_ne_zero
    all_goals linarith
  set C : ℝ := (f (t0 + u * h) - bern7Interp y u) / bern7NodePoly u
  let g : ℝ → ℝ := fun s => f (t0 + h * s) - bern7Interp y s - C * bern7NodePoly s
  have hg_cd : ContDiff ℝ 8 g := by
    have h1 : ContDiff ℝ 8 (fun s => f (t0 + h * s)) :=
      hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h2 : ContDiff ℝ 8 (bern7Interp y) := (contDiff_bern7Interp y).of_le le_top
    have h3 : ContDiff ℝ 8 (fun s => C * bern7NodePoly s) := by
      unfold bern7NodePoly; fun_prop
    exact (h1.sub h2).sub h3
  let pts : Fin 9 → ℝ
    | ⟨0, _⟩ => -3 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => u
    | ⟨5, _⟩ => 1  | ⟨6, _⟩ => 2  | ⟨7, _⟩ => 3  | ⟨8, _⟩ => 4
  have hmono : StrictMono pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;> linarith
  have hnode : ∀ k : Fin 8, g ((k.1 : ℝ) - 3) = 0 := by
    intro k
    dsimp only [g]
    rw [bern7Interp_at_node y k, bern7NodePoly_at_node k, mul_zero, sub_zero]
    dsimp only [y]
    rw [mul_comm h _, sub_self]
  have hroots : ∀ i : Fin 9, g (pts i) = 0 := by
    intro i; match i with
    | ⟨0, _⟩ => have := hnode 0; norm_num at this; exact this
    | ⟨1, _⟩ => have := hnode 1; norm_num at this; exact this
    | ⟨2, _⟩ => have := hnode 2; norm_num at this; exact this
    | ⟨3, _⟩ => have := hnode 3; norm_num at this; exact this
    | ⟨4, _⟩ =>
      dsimp only [pts, g, C]; rw [mul_comm h u]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hω_ne).symm
    | ⟨5, _⟩ => have := hnode 4; norm_num at this; exact this
    | ⟨6, _⟩ => have := hnode 5; norm_num at this; exact this
    | ⟨7, _⟩ => have := hnode 6; norm_num at this; exact this
    | ⟨8, _⟩ => have := hnode 7; norm_num at this; exact this
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_roots 8 g hg_cd pts hmono hroots
  have hξ_lo : -3 ≤ ξ := by simpa [pts] using hξ_mem.1
  have hξ_hi : ξ ≤ 4 := by simpa [pts] using hξ_mem.2
  have hg8 : iteratedDeriv 8 g ξ = h ^ 8 * iteratedDeriv 8 f (t0 + h * ξ) - C * 40320 := by
    dsimp only [g]
    have h1 : ContDiffAt ℝ 8 (fun s => f (t0 + h * s)) ξ :=
      (hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
    have h2 : ContDiffAt ℝ 8 (bern7Interp y) ξ := ((contDiff_bern7Interp y).of_le le_top).contDiffAt
    have h3 : ContDiffAt ℝ 8 (fun s => C * bern7NodePoly s) ξ := by
      have : ContDiff ℝ 8 (fun s => C * bern7NodePoly s) := by unfold bern7NodePoly; fun_prop
      exact this.contDiffAt
    rw [iteratedDeriv_fun_sub (h1.sub h2) h3, iteratedDeriv_fun_sub h1 h2,
      iteratedDeriv_comp_affine hf t0 h ξ, iteratedDeriv_eight_bern7Interp, sub_zero,
      iteratedDeriv_const_mul_field, iteratedDeriv_eight_bern7NodePoly]
  rw [hg8] at hξ_zero
  have hC_eq : C = h ^ 8 * iteratedDeriv 8 f (t0 + h * ξ) / 40320 := by linarith
  have hdiff_eq : f (t0 + u * h) - bern7Interp y u = C * bern7NodePoly u := by
    dsimp only [C]; exact (div_mul_cancel₀ _ hω_ne).symm
  have hξ_in : t0 + h * ξ ∈ Set.Icc (t0 - 3 * h) (t0 + 4 * h) := ⟨by nlinarith, by nlinarith⟩
  have hDξ := hD8 (t0 + h * ξ) hξ_in
  have hω := abs_bern7NodePoly_le hu0 hu1
  rw [hdiff_eq, hC_eq, abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos hh 8),
    abs_of_pos (by norm_num : (0 : ℝ) < 40320)]
  calc h ^ 8 * |iteratedDeriv 8 f (t0 + h * ξ)| / 40320 * |bern7NodePoly u|
      ≤ (h ^ 8 * D8 / 40320) * (105 / 16 : ℝ) ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDξ (pow_nonneg hh.le 8)) (by norm_num))
          hω (abs_nonneg _) (by positivity)
    _ = D8 * h ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 := by ring

/-- **Full Noisy-Stencil Degree-7 Bernstein Upper Enclosure** on `[t0, t0 + h]`:
    combines Bernstein convex-hull non-negativity + partition of unity, Lebesgue row `L¹ ≤ 8/5`,
    and the degree-7 Cauchy remainder `D₈ h⁸ (105/16)² / 40320`. -/
theorem bern7_noisy_upper_enclosure {f : ℝ → ℝ} {t0 h D8 eps M : ℝ} {yHat : Fin 8 → ℝ}
    (hf : ContDiff ℝ 8 f) (hh : 0 < h)
    (hD8 : ∀ t ∈ Set.Icc (t0 - 3 * h) (t0 + 4 * h), |iteratedDeriv 8 f t| ≤ D8)
    (hy : ∀ i : Fin 8, |yHat i - f (t0 + ((i.1 : ℝ) - 3) * h)| ≤ eps)
    (hB : ∀ k : Fin 8, bern7Coeff yHat k ≤ M) :
    ∀ t ∈ Set.Icc t0 (t0 + h),
      f t ≤ M + (8 / 5) * eps + D8 * h ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 := by
  intro t ⟨ht0, hth⟩
  set u : ℝ := (t - t0) / h
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hh.le
  have hu1 : u ≤ 1 := (div_le_one hh).mpr (by linarith)
  have ht_eq : t0 + u * h = t := by dsimp only [u]; field_simp [hh.ne']; ring
  let y : Fin 8 → ℝ := fun i => f (t0 + ((i.1 : ℝ) - 3) * h)
  have herr := (abs_le.mp (bern7_interp_error_le hf hh hD8 hu0 hu1)).2
  rw [ht_eq] at herr
  have hBtrue : ∀ k : Fin 8, bern7Coeff y k ≤ M + (8 / 5) * eps := fun k => by
    have hd := (abs_le.mp (bern7Coeff_sub_le hy k)).1
    linarith [hB k]
  have hpoly := bern7_convex_le hu0 hu1 hBtrue
  unfold bern7Interp at herr
  linarith

/-! ### 1B. Exact `k`-th Derivative Bounds for `-gvBoxSumM` and `+gvBoxSumm` -/

private lemma contDiff_exp_mul_I_re (γ : ℝ) (K : ℂ) :
    ContDiff ℝ ⊤ (fun t : ℝ => (Complex.exp (((γ * t : ℝ) : ℂ) * I) * K).re) := by
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ => Complex.exp (((γ * t : ℝ) : ℂ) * I) * K) := by
    have harg : ContDiff ℝ ⊤ (fun t : ℝ => ((γ * t : ℝ) : ℂ) * I) := by
      have : (fun t : ℝ => ((γ * t : ℝ) : ℂ) * I) = fun t : ℝ => ((γ : ℂ) * I) * (t : ℂ) := by
        ext t; push_cast; ring
      rw [this]
      exact contDiff_const.mul Complex.ofRealCLM.contDiff
    exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp harg |>.mul contDiff_const
  exact Complex.reCLM.contDiff.comp h1

private lemma iteratedDeriv_exp_mul_I_re (γ : ℝ) :
    ∀ (k : ℕ) (K : ℂ) (t : ℝ),
      iteratedDeriv k (fun u : ℝ => (Complex.exp (((γ * u : ℝ) : ℂ) * I) * K).re) t =
        (Complex.exp (((γ * t : ℝ) : ℂ) * I) * (((γ : ℂ) * I) ^ k * K)).re := by
  intro k
  induction k with
  | zero => intro K t; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro K t
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun u : ℝ => (Complex.exp (((γ * u : ℝ) : ℂ) * I) * K).re) =
        fun u : ℝ => (Complex.exp (((γ * u : ℝ) : ℂ) * I) * ((γ : ℂ) * I * K)).re := by
      ext u
      have harg : HasDerivAt (fun r : ℝ => ((γ * r : ℝ) : ℂ) * I) ((γ : ℂ) * I) u := by
        have : (fun r : ℝ => ((γ * r : ℝ) : ℂ) * I) = fun r : ℝ => (r : ℂ) * ((γ : ℂ) * I) := by
          ext r; push_cast; ring
        rw [this]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const ((γ : ℂ) * I)
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((γ * r : ℝ) : ℂ) * I) * K)
          (Complex.exp (((γ * u : ℝ) : ℂ) * I) * ((γ : ℂ) * I) * K) u :=
        ((Complex.hasDerivAt_exp _).comp u harg).mul_const K
      have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hexp).deriv
      change deriv (fun r : ℝ => (Complex.exp (((γ * r : ℝ) : ℂ) * I) * K).re) u =
        (Complex.exp (((γ * u : ℝ) : ℂ) * I) * ((γ : ℂ) * I) * K).re at hre
      rw [hre, mul_assoc]
    rw [hderiv, ih ((γ : ℂ) * I * K) t]
    congr 2; rw [pow_succ]; ring

/-- **Smoothness & Exact `k`-th Derivative Bound for `-gvBoxSumM` and `+gvBoxSumm`**
    at ANY fixed `σ, H` and ANY `ZeroBox` list `bs`. -/
theorem gvBoxSum_iteratedDeriv_bound (σ H : ℝ) (bs : List Buthe.ZeroBox) (k : ℕ) :
    ContDiff ℝ ⊤ (fun t : ℝ => -gvBoxSumM σ H (Real.exp t) bs) ∧
    ContDiff ℝ ⊤ (fun t : ℝ => gvBoxSumm σ H (Real.exp t) bs) ∧
    (∀ t : ℝ,
      |iteratedDeriv k (fun u => -gvBoxSumM σ H (Real.exp u) bs) t| ≤
        2 * (bs.map fun b => (b.multiplicity : ℝ) * |boxClampedMid H b| ^ k *
          ‖gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖).sum ∧
      |iteratedDeriv k (fun u => gvBoxSumm σ H (Real.exp u) bs) t| ≤
        2 * (bs.map fun b => (b.multiplicity : ℝ) * |boxClampedMid H b| ^ k *
          ‖gvKm_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖).sum) := by
  have hgen : ∀ (K : ℂ → ℂ),
      ContDiff ℝ ⊤ (fun t : ℝ => 2 * (bs.map fun b => (b.multiplicity : ℝ) *
        (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
          K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum) ∧
      ∀ t : ℝ,
        |iteratedDeriv k (fun u : ℝ => 2 * (bs.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * u : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum) t| ≤
        2 * (bs.map fun b => (b.multiplicity : ℝ) * |boxClampedMid H b| ^ k *
          ‖K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖).sum := by
    intro K
    have hlist : ∀ (L : List Buthe.ZeroBox),
        ContDiff ℝ ⊤ (fun t : ℝ => (L.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum) ∧
        ∀ t : ℝ,
          |iteratedDeriv k (fun u : ℝ => (L.map fun b => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * u : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum) t| ≤
          (L.map fun b => (b.multiplicity : ℝ) * |boxClampedMid H b| ^ k *
            ‖K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖).sum := by
      intro L
      induction L with
      | nil =>
        refine ⟨by simp [contDiff_const], fun t => ?_⟩
        simp only [List.map_nil, List.sum_nil]
        cases k with
        | zero => simp
        | succ m => simp
      | cons b rest ih =>
        have hhd_cd : ContDiff ℝ ⊤ (fun t : ℝ => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re) :=
          contDiff_const.mul (contDiff_exp_mul_I_re _ _)
        have hcons_eq : (fun u : ℝ => ((b :: rest).map fun b' => (b'.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b' * u : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b' : ℂ) * I)).re).sum) =
            fun u => (b.multiplicity : ℝ) *
              (Complex.exp (((boxClampedMid H b * u : ℝ) : ℂ) * I) *
                K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re +
              (rest.map fun b' => (b'.multiplicity : ℝ) *
                (Complex.exp (((boxClampedMid H b' * u : ℝ) : ℂ) * I) *
                  K ((1 / 2 : ℂ) + (boxClampedMid H b' : ℂ) * I)).re).sum := by
          ext u; simp
        rw [hcons_eq]
        refine ⟨hhd_cd.add ih.1, fun t => ?_⟩
        rw [iteratedDeriv_fun_add (hhd_cd.of_le le_top).contDiffAt (ih.1.of_le le_top).contDiffAt]
        have hhd_b : |iteratedDeriv k (fun u : ℝ => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * u : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re) t| ≤
            (b.multiplicity : ℝ) * |boxClampedMid H b| ^ k *
              ‖K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖ := by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul_I_re, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add hhd_b (ih.2 t))
    have ⟨hcd, hbd⟩ := hlist bs
    refine ⟨contDiff_const.mul hcd, fun t => ?_⟩
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hbd t) (by norm_num)
  have hM_eq : (fun t : ℝ => -gvBoxSumM σ H (Real.exp t) bs) =
      fun t => 2 * (bs.map fun b => (b.multiplicity : ℝ) *
        (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
          (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I))).re).sum := by
    ext t; unfold gvBoxSumM gvBoxTermM; rw [Real.log_exp]
    have hneg : ∀ L : List Buthe.ZeroBox,
        -(L.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
            gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum =
        (L.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
            (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I))).re).sum := by
      intro L; induction L with
      | nil => simp
      | cons b rest ih => simp only [List.map_cons, List.sum_cons, mul_neg, Complex.neg_re] at ih ⊢; linarith
    rw [← mul_neg, hneg]
  have hm_eq : (fun t : ℝ => gvBoxSumm σ H (Real.exp t) bs) =
      fun t => 2 * (bs.map fun b => (b.multiplicity : ℝ) *
        (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
          gvKm_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum := by
    ext t; unfold gvBoxSumm gvBoxTermm; rw [Real.log_exp]
  have ⟨hcdM, hbdM⟩ := hgen (fun s => -gvKM_pos σ H s)
  have ⟨hcdm, hbdm⟩ := hgen (gvKm_pos σ H)
  rw [← hM_eq] at hcdM hbdM
  rw [← hm_eq] at hcdm hbdm
  refine ⟨hcdM, hcdm, fun t => ⟨?_, hbdm t⟩⟩
  have hnorm_neg : (bs.map fun b => (b.multiplicity : ℝ) * |boxClampedMid H b| ^ k *
        ‖-gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖) =
      (bs.map fun b => (b.multiplicity : ℝ) * |boxClampedMid H b| ^ k *
        ‖gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖) := by
    congr 1; ext b; rw [norm_neg]
  rw [← hnorm_neg]; exact hbdM t

/-! ### 2. Soundness of Bidirectional Complex-Ball Frequency-Binned FFT -/

/-- **Single-DFT Bidirectional Channel Packing Identity**:
    packing `c = (a + i b) * z` and `d = conj((a - i b) * z)` recovers BOTH
    `2 Re(a z)` in the real part and `2 Re(b z)` in the imaginary part simultaneously! -/
theorem bidir_channel_packing_eq (a b z : ℂ) :
    let c := (a + I * b) * z
    let d := starRingEnd ℂ ((a - I * b) * z)
    (c + d).re = 2 * (a * z).re ∧ (c + d).im = 2 * (b * z).re := by
  intro c d
  dsimp only [c, d]
  constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- **Exact Real-Variable Complex Exponential Taylor Remainder (`|θ|^r / r!`)**:
    holds for ALL `θ ∈ ℝ` (including `|θ| ≤ π/2 > 1`!) and ALL `r ∈ ℕ`, proved via
    the integral remainder formula using `‖e^{i u}‖ = 1` along `[0, θ]`. -/
theorem norm_cexp_I_sub_taylor_le :
    ∀ (r : ℕ) (θ : ℝ),
      ‖Complex.exp ((θ : ℂ) * I) - ∑ p ∈ Finset.range r, ((θ : ℂ) * I) ^ p / (p.factorial : ℂ)‖ ≤
        |θ| ^ r / (r.factorial : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro θ
    simp [Complex.norm_exp_ofReal_mul_I]
  | succ r ih =>
    intro θ
    let E : ℕ → ℝ → ℂ := fun m u =>
      Complex.exp ((u : ℂ) * I) - ∑ p ∈ Finset.range m, ((u : ℂ) * I) ^ p / (p.factorial : ℂ)
    change ‖E (r + 1) θ‖ ≤ |θ| ^ (r + 1) / ((r + 1).factorial : ℝ)
    have hE0 : E (r + 1) 0 = 0 := by
      dsimp only [E]
      rw [Finset.sum_range_succ']
      simp [Finset.sum_eq_zero]
    have hDeriv : ∀ u : ℝ, HasDerivAt (E (r + 1)) (I * E r u) u := by
      intro u
      have harg : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * I))
          (Complex.exp ((u : ℂ) * I) * I) u := (Complex.hasDerivAt_exp _).comp u harg
      have hsum : HasDerivAt (fun x : ℝ => ∑ p ∈ Finset.range (r + 1), ((x : ℂ) * I) ^ p / (p.factorial : ℂ))
          (I * ∑ p ∈ Finset.range r, ((u : ℂ) * I) ^ p / (p.factorial : ℂ)) u := by
        have hstep : ∀ m : ℕ, HasDerivAt
            (fun x : ℝ => ∑ p ∈ Finset.range (m + 1), ((x : ℂ) * I) ^ p / (p.factorial : ℂ))
            (I * ∑ p ∈ Finset.range m, ((u : ℂ) * I) ^ p / (p.factorial : ℂ)) u := by
          intro m
          induction m with
          | zero => simp [hasDerivAt_const]
          | succ m ihm =>
            have hfn : (fun x : ℝ => ∑ p ∈ Finset.range (m + 2), ((x : ℂ) * I) ^ p / (p.factorial : ℂ)) =
                fun x : ℝ => (∑ p ∈ Finset.range (m + 1), ((x : ℂ) * I) ^ p / (p.factorial : ℂ)) +
                  ((x : ℂ) * I) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ) := by
              ext x; exact Finset.sum_range_succ _ (m + 1)
            rw [hfn]
            have hterm : HasDerivAt (fun x : ℝ => ((x : ℂ) * I) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ))
                (I * (((u : ℂ) * I) ^ m / ((m.factorial : ℕ) : ℂ))) u := by
              have hp := (harg.pow (m + 1)).div_const (((m + 1).factorial : ℕ) : ℂ)
              have hfac : (((m + 1).factorial : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ) := by
                rw [Nat.factorial_succ]; push_cast; rfl
              have hne1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
              have hne2 : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
              refine hp.congr_deriv ?_
              rw [hfac]; field_simp [hne1, hne2]; simp
            have hadd := ihm.add hterm
            refine hadd.congr_deriv ?_
            rw [Finset.sum_range_succ]; ring
        exact hstep r
      refine (hexp.sub hsum).congr_deriv ?_
      dsimp only [E]; ring
    have hcont : Continuous (fun u : ℝ => I * E r u) := by
      dsimp only [E]
      have h1 : Continuous (fun u : ℝ => Complex.exp ((u : ℂ) * I)) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      have h2 : Continuous (fun u : ℝ => ∑ p ∈ Finset.range r, ((u : ℂ) * I) ^ p / (p.factorial : ℂ)) :=
        continuous_finsetSum _ fun p _ =>
          ((Complex.continuous_ofReal.mul continuous_const).pow p).div_const _
      exact continuous_const.mul (h1.sub h2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
      (fun u _ => hDeriv u) (hcont.intervalIntegrable 0 θ)
    rw [hE0, sub_zero] at hftc
    rw [← hftc]
    have hbd_all : ∀ u : ℝ, ‖I * E r u‖ ≤ |u| ^ r / (r.factorial : ℝ) := fun u => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih u
    rcases le_or_gt 0 θ with hθ | hθ
    · have hint_bd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hθ
        (Filter.Eventually.of_forall fun u _ => hbd_all u)
        (((continuous_abs.pow r).div_const _).intervalIntegrable 0 θ)
      have heq : ∫ u in (0 : ℝ)..θ, |u| ^ r / (r.factorial : ℝ) =
          ∫ u in (0 : ℝ)..θ, u ^ r / (r.factorial : ℝ) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le hθ] at hu
          rw [abs_of_nonneg hu.1]
      refine hint_bd.trans_eq ?_
      rw [heq, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero r),
        sub_zero, abs_of_nonneg hθ, Nat.factorial_succ, Nat.cast_mul, div_div,
        mul_comm ((r + 1 : ℕ) : ℝ)]
      push_cast; ring
    · have hθ' : 0 ≤ -θ := by linarith
      rw [intervalIntegral.integral_symm, norm_neg]
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hθ.le
        (Filter.Eventually.of_forall fun u _ => hbd_all u)
        (((continuous_abs.pow r).div_const _).intervalIntegrable θ 0)
      have heq : ∫ u in θ..0, |u| ^ r / (r.factorial : ℝ) =
          ∫ u in (0 : ℝ)..(-θ), u ^ r / (r.factorial : ℝ) := by
        have hsub := intervalIntegral.integral_comp_neg (a := θ) (b := 0)
          (f := fun u : ℝ => |u| ^ r / (r.factorial : ℝ))
        simp only [neg_zero, abs_neg] at hsub
        rw [hsub]
        exact intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le hθ'] at hu
          rw [abs_of_nonneg hu.1]
      refine hint_bd.trans_eq ?_
      rw [heq, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero r),
        sub_zero, abs_of_neg hθ, Nat.factorial_succ, Nat.cast_mul, div_div,
        mul_comm ((r + 1 : ℕ) : ℝ)]
      push_cast; ring

/-- Complex DFT of length `M` evaluated at signed index `m : ℤ`. -/
def dftAt (M : ℕ) (bins : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ q ∈ Finset.range M, bins q * Complex.exp (-2 * (Real.pi : ℂ) * I * (q : ℂ) * (m : ℂ) / (M : ℂ))

/-- Frequency-binned bidirectional complex DFT evaluator of Taylor order `r` for `N` frequencies:
    bins each frequency `γ_n` at integer bin `k_n` with residual `δ_n = (γ_n h - 2π k_n / M) * halfM`
    into BOTH `(-k_n) mod M` (with `(a_n + i b_n) e^{i γ_n t_c}`) and `k_n mod M`
    (with `conj((a_n - i b_n) e^{i γ_n t_c})`), runs ONE complex DFT per Taylor order `p < r`,
    and evaluates the degree-`(r - 1)` polynomial at `r_j = (j - halfM) / halfM`. -/
def fftBidirBins {N : ℕ} (M : ℕ) (tc : ℝ) (γ : Fin N → ℝ) (a b : Fin N → ℂ)
    (k : Fin N → ℤ) (δ : Fin N → ℝ) (p : ℕ) (q : ℕ) : ℂ :=
  ∑ n : Fin N,
    let z := Complex.exp (((γ n * tc : ℝ) : ℂ) * I)
    let c := (a n + I * b n) * z * (((δ n : ℂ) * I) ^ p / (p.factorial : ℂ))
    let d := starRingEnd ℂ ((a n - I * b n) * z) * (((-(δ n) : ℂ) * I) ^ p / (p.factorial : ℂ))
    (if (((-k n) % (M : ℤ)).toNat = q) then c else 0) +
    (if ((k n % (M : ℤ)).toNat = q) then d else 0)

def fftBidirEval {N : ℕ} (M halfM r : ℕ) (tc : ℝ) (γ : Fin N → ℝ) (a b : Fin N → ℂ)
    (k : Fin N → ℤ) (δ : Fin N → ℝ) (j : ℕ) : ℂ :=
  let rj : ℝ := ((j : ℝ) - (halfM : ℝ)) / (halfM : ℝ)
  ∑ p ∈ Finset.range r, (rj : ℂ) ^ p *
    dftAt M (fftBidirBins M tc γ a b k δ p) ((j : ℤ) - (halfM : ℤ))

private lemma cexp_dft_mod_eq {M : ℕ} (hM : 0 < M) (idx m : ℤ) :
    Complex.exp (-2 * (Real.pi : ℂ) * I * ((idx % (M : ℤ)).toNat : ℂ) * (m : ℂ) / (M : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * I * (idx : ℂ) * (m : ℂ) / (M : ℂ)) := by
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hmod_nn : 0 ≤ idx % (M : ℤ) := Int.emod_nonneg idx hMpos.ne'
  have htoNat : (((idx % (M : ℤ)).toNat : ℕ) : ℤ) = idx % (M : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hdiv : idx = (M : ℤ) * (idx / (M : ℤ)) + idx % (M : ℤ) := (Int.mul_ediv_add_emod idx (M : ℤ)).symm
  have hdiff : ((idx % (M : ℤ)).toNat : ℂ) = (idx : ℂ) - (M : ℂ) * ((idx / (M : ℤ) : ℤ) : ℂ) := by
    have hZ : (((idx % (M : ℤ)).toNat : ℕ) : ℤ) = idx - (M : ℤ) * (idx / (M : ℤ)) := by omega
    exact_mod_cast hZ
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have harg : -2 * (Real.pi : ℂ) * I * ((idx % (M : ℤ)).toNat : ℂ) * (m : ℂ) / (M : ℂ) =
      -2 * (Real.pi : ℂ) * I * (idx : ℂ) * (m : ℂ) / (M : ℂ) +
        (((idx / (M : ℤ) * m : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * I) := by
    rw [hdiff]; push_cast; field_simp [hMC]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Soundness of Bidirectional Complex-Ball Frequency-Binned FFT**:
    when `M = 2 * halfM > 0`, `δ_n = (γ_n h - 2π k_n / M) * halfM` with `|δ_n| ≤ dmax`,
    and grid point `t_j = t_c + (j - halfM) * h` has `|r_j| ≤ 1`:
    the real part of `fftBidirEval` encloses `2 ∑ Re(a_n e^{i γ_n t_j})` AND the imaginary part
    simultaneously encloses `2 ∑ Re(b_n e^{i γ_n t_j})`, both within
    `(∑ 2 (‖a_n‖ + ‖b_n‖)) * dmax^r / r!`! -/
theorem bidir_freq_binned_fft_sound {N M halfM r j : ℕ} {tc h dmax : ℝ}
    {γ : Fin N → ℝ} {a b : Fin N → ℂ} {k : Fin N → ℤ} {δ : Fin N → ℝ}
    (hhalf : 0 < halfM) (hM : M = 2 * halfM)
    (hδ_eq : ∀ n : Fin N, δ n = (γ n * h - 2 * Real.pi * (k n : ℝ) / (M : ℝ)) * (halfM : ℝ))
    (hδ_le : ∀ n : Fin N, |δ n| ≤ dmax)
    (hj : j ≤ 2 * halfM) :
    let tj : ℝ := tc + ((j : ℝ) - (halfM : ℝ)) * h
    let out : ℂ := fftBidirEval M halfM r tc γ a b k δ j
    let normL1 : ℝ := ∑ n : Fin N, 2 * (‖a n‖ + ‖b n‖)
    |out.re - 2 * ∑ n : Fin N, (a n * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)).re| ≤
      normL1 * dmax ^ r / (r.factorial : ℝ) ∧
    |out.im - 2 * ∑ n : Fin N, (b n * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)).re| ≤
      normL1 * dmax ^ r / (r.factorial : ℝ) := by
  intro tj out normL1
  have hMpos : 0 < M := by omega
  have hMposZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hMpos
  have hhalfR : (0 : ℝ) < (halfM : ℝ) := Nat.cast_pos.mpr hhalf
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  set rj : ℝ := ((j : ℝ) - (halfM : ℝ)) / (halfM : ℝ)
  have hrj_le : |rj| ≤ 1 := by
    dsimp only [rj]
    rw [abs_div, abs_of_pos hhalfR, div_le_one hhalfR, abs_le]
    have hjR : (j : ℝ) ≤ 2 * (halfM : ℝ) := by exact_mod_cast hj
    constructor <;> linarith
  set mZ : ℤ := (j : ℤ) - (halfM : ℤ)
  -- Step 1: exact algebraic collapse of the binned DFT sum for each order p
  have hdft_collapse : ∀ p : ℕ,
      dftAt M (fftBidirBins M tc γ a b k δ p) mZ =
      ∑ n : Fin N,
        (let z := Complex.exp (((γ n * tc : ℝ) : ℂ) * I)
         let ePos := Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))
         let eNeg := Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))
         (a n + I * b n) * z * ePos * (((δ n : ℂ) * I) ^ p / (p.factorial : ℂ)) +
         starRingEnd ℂ ((a n - I * b n) * z) * eNeg * (((-(δ n) : ℂ) * I) ^ p / (p.factorial : ℂ))) := by
    intro p
    unfold dftAt fftBidirBins
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    set z := Complex.exp (((γ n * tc : ℝ) : ℂ) * I)
    set c := (a n + I * b n) * z * (((δ n : ℂ) * I) ^ p / (p.factorial : ℂ))
    set d := starRingEnd ℂ ((a n - I * b n) * z) * (((-(δ n) : ℂ) * I) ^ p / (p.factorial : ℂ))
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    have hq1_lt : ((-k n) % (M : ℤ)).toNat < M := by
      have h1 : (-k n) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos (-k n) hMposZ
      have h0 : 0 ≤ (-k n) % (M : ℤ) := Int.emod_nonneg (-k n) hMposZ.ne'
      omega
    have hq2_lt : (k n % (M : ℤ)).toNat < M := by
      have h1 : k n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos (k n) hMposZ
      have h0 : 0 ≤ k n % (M : ℤ) := Int.emod_nonneg (k n) hMposZ.ne'
      omega
    rw [Finset.sum_ite_eq (Finset.range M), Finset.sum_ite_eq (Finset.range M)]
    simp only [Finset.mem_range, hq1_lt, hq2_lt, ↓reduceIte, cexp_dft_mod_eq hMpos]
    have hneg_arg : -2 * (Real.pi : ℂ) * I * ((-k n : ℤ) : ℂ) * (mZ : ℂ) / (M : ℂ) =
        2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ) := by push_cast; ring
    rw [hneg_arg]
    dsimp only [c, d]; ring
  -- Step 2: express target complex sum `target = (2 ∑ Re(a_n e^{i γ_n t_j}), 2 ∑ Re(b_n e^{i γ_n t_j}))`
  set target : ℂ := ∑ n : Fin N,
    let zt := Complex.exp (((γ n * tj : ℝ) : ℂ) * I)
    (a n + I * b n) * zt + starRingEnd ℂ ((a n - I * b n) * zt)
  have htarget_re : target.re = 2 * ∑ n : Fin N, (a n * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)).re := by
    dsimp only [target]
    rw [Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => (bidir_channel_packing_eq (a n) (b n) _).1
  have htarget_im : target.im = 2 * ∑ n : Fin N, (b n * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)).re := by
    dsimp only [target]
    rw [Complex.im_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => (bidir_channel_packing_eq (a n) (b n) _).2
  -- Step 3: bound `‖out - target‖ ≤ normL1 * dmax^r / r!`
  have hnorm_total : ‖out - target‖ ≤ normL1 * dmax ^ r / (r.factorial : ℝ) := by
    have hout_eq : out = ∑ n : Fin N,
        (let z := Complex.exp (((γ n * tc : ℝ) : ℂ) * I)
         let ePos := Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))
         let eNeg := Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))
         (a n + I * b n) * z * ePos *
           (∑ p ∈ Finset.range r, ((δ n * rj : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ)) +
         starRingEnd ℂ ((a n - I * b n) * z) * eNeg *
           (∑ p ∈ Finset.range r, ((-(δ n * rj) : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ))) := by
      dsimp only [out, fftBidirEval]
      have hrj_eq : ((j : ℝ) - (halfM : ℝ)) / (halfM : ℝ) = rj := rfl
      rw [hrj_eq]
      have h1 : ∑ p ∈ Finset.range r, (rj : ℂ) ^ p * dftAt M (fftBidirBins M tc γ a b k δ p) mZ =
          ∑ p ∈ Finset.range r, ∑ n : Fin N,
            (let z := Complex.exp (((γ n * tc : ℝ) : ℂ) * I)
             let ePos := Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))
             let eNeg := Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))
             (a n + I * b n) * z * ePos * (((δ n * rj : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ)) +
             starRingEnd ℂ ((a n - I * b n) * z) * eNeg *
               (((-(δ n * rj) : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ))) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hdft_collapse p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast; simp only [mul_pow, neg_mul]; ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hout_eq]
    dsimp only [target]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n : Fin N,
        ‖((a n + I * b n) * Complex.exp (((γ n * tc : ℝ) : ℂ) * I) *
            Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
            (∑ p ∈ Finset.range r, ((δ n * rj : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ)) +
          starRingEnd ℂ ((a n - I * b n) * Complex.exp (((γ n * tc : ℝ) : ℂ) * I)) *
            Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
            (∑ p ∈ Finset.range r, ((-(δ n * rj) : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ))) -
         ((a n + I * b n) * Complex.exp (((γ n * tj : ℝ) : ℂ) * I) +
          starRingEnd ℂ ((a n - I * b n) * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)))‖ ≤
        2 * (‖a n‖ + ‖b n‖) * dmax ^ r / (r.factorial : ℝ) := by
      intro n
      have hphase : γ n * tj = γ n * tc + 2 * Real.pi * (k n : ℝ) * (mZ : ℝ) / (M : ℝ) + δ n * rj := by
        have hmZ : (mZ : ℝ) = (j : ℝ) - (halfM : ℝ) := by dsimp only [mZ]; push_cast; rfl
        rw [hδ_eq n, hmZ]; dsimp only [tj, rj]; field_simp [hhalfR.ne', hMR.ne']; ring
      have hzt_split : Complex.exp (((γ n * tj : ℝ) : ℂ) * I) =
          Complex.exp (((γ n * tc : ℝ) : ℂ) * I) *
          Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
          Complex.exp (((δ n * rj : ℝ) : ℂ) * I) := by
        rw [hphase, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hzt_conj : starRingEnd ℂ ((a n - I * b n) * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)) =
          starRingEnd ℂ ((a n - I * b n) * Complex.exp (((γ n * tc : ℝ) : ℂ) * I)) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
          Complex.exp (((-(δ n * rj) : ℝ) : ℂ) * I) := by
        rw [hzt_split, ← mul_assoc, ← mul_assoc, map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
        congr 1
        · congr 1; congr 1
          have : (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) =
              (((2 * Real.pi * (k n : ℝ) * (mZ : ℝ) / (M : ℝ) : ℝ) : ℂ)) * I := by push_cast; ring
          rw [this, map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        · congr 1; simp
      have hsum_eq : ∀ θ : ℝ,
          ∑ p ∈ Finset.range r, ((θ : ℂ) ^ p * I ^ p / (p.factorial : ℂ)) =
          ∑ p ∈ Finset.range r, ((θ : ℂ) * I) ^ p / (p.factorial : ℂ) := fun θ =>
        Finset.sum_congr rfl fun p _ => by rw [mul_pow]
      have hdiff_split :
          ((a n + I * b n) * Complex.exp (((γ n * tc : ℝ) : ℂ) * I) *
              Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
              (∑ p ∈ Finset.range r, ((δ n * rj : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ)) +
            starRingEnd ℂ ((a n - I * b n) * Complex.exp (((γ n * tc : ℝ) : ℂ) * I)) *
              Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
              (∑ p ∈ Finset.range r, ((-(δ n * rj) : ℝ) : ℂ) ^ p * I ^ p / (p.factorial : ℂ))) -
          ((a n + I * b n) * Complex.exp (((γ n * tj : ℝ) : ℂ) * I) +
            starRingEnd ℂ ((a n - I * b n) * Complex.exp (((γ n * tj : ℝ) : ℂ) * I))) =
          (a n + I * b n) * Complex.exp (((γ n * tc : ℝ) : ℂ) * I) *
            Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
            ((∑ p ∈ Finset.range r, ((δ n * rj : ℝ) * I) ^ p / (p.factorial : ℂ)) -
              Complex.exp (((δ n * rj : ℝ) : ℂ) * I)) +
          starRingEnd ℂ ((a n - I * b n) * Complex.exp (((γ n * tc : ℝ) : ℂ) * I)) *
            Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ)) *
            ((∑ p ∈ Finset.range r, ((-(δ n * rj) : ℝ) * I) ^ p / (p.factorial : ℂ)) -
              Complex.exp (((-(δ n * rj) : ℝ) : ℂ) * I)) := by
        rw [hzt_conj, hzt_split, hsum_eq (δ n * rj), hsum_eq (-(δ n * rj))]; ring
      rw [hdiff_split]
      have hθ_le : |δ n * rj| ≤ dmax := by
        rw [abs_mul]
        calc |δ n| * |rj| ≤ |δ n| * 1 := mul_le_mul_of_nonneg_left hrj_le (abs_nonneg _)
          _ = |δ n| := mul_one _
          _ ≤ dmax := hδ_le n
      have hpow_le : |δ n * rj| ^ r ≤ dmax ^ r := pow_le_pow_left₀ (abs_nonneg _) hθ_le r
      have ht1 : ‖(∑ p ∈ Finset.range r, ((δ n * rj : ℝ) * I) ^ p / (p.factorial : ℂ)) -
            Complex.exp (((δ n * rj : ℝ) : ℂ) * I)‖ ≤ dmax ^ r / (r.factorial : ℝ) := by
        rw [norm_sub_rev]
        exact (norm_cexp_I_sub_taylor_le r (δ n * rj)).trans
          (div_le_div_of_nonneg_right hpow_le (by positivity))
      have ht2 : ‖(∑ p ∈ Finset.range r, ((-(δ n * rj) : ℝ) * I) ^ p / (p.factorial : ℂ)) -
            Complex.exp (((-(δ n * rj) : ℝ) : ℂ) * I)‖ ≤ dmax ^ r / (r.factorial : ℝ) := by
        rw [norm_sub_rev]
        have h1 := norm_cexp_I_sub_taylor_le r (-(δ n * rj))
        rw [abs_neg] at h1
        exact h1.trans (div_le_div_of_nonneg_right hpow_le (by positivity))
      have he1 : ‖Complex.exp (2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ) =
            (((2 * Real.pi * (k n : ℝ) * (mZ : ℝ) / (M : ℝ) : ℝ) : ℂ)) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have he2 : ‖Complex.exp (-2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ))‖ = 1 := by
        have : -2 * (Real.pi : ℂ) * I * (k n : ℂ) * (mZ : ℂ) / (M : ℂ) =
            (((-2 * Real.pi * (k n : ℝ) * (mZ : ℝ) / (M : ℝ) : ℝ) : ℂ)) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hab1 : ‖a n + I * b n‖ ≤ ‖a n‖ + ‖b n‖ := by
        calc ‖a n + I * b n‖ ≤ ‖a n‖ + ‖I * b n‖ := norm_add_le _ _
          _ = ‖a n‖ + ‖b n‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      have hab2 : ‖a n - I * b n‖ ≤ ‖a n‖ + ‖b n‖ := by
        calc ‖a n - I * b n‖ ≤ ‖a n‖ + ‖I * b n‖ := norm_sub_le _ _
          _ = ‖a n‖ + ‖b n‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, he1, mul_one, mul_one,
        norm_mul, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_exp_ofReal_mul_I, he2, mul_one, mul_one]
      have hp1 := mul_le_mul hab1 ht1 (norm_nonneg _) (by positivity)
      have hp2 := mul_le_mul hab2 ht2 (norm_nonneg _) (by positivity)
      linarith [hp1, hp2, (show (‖a n‖ + ‖b n‖) * (dmax ^ r / (r.factorial : ℝ)) +
        (‖a n‖ + ‖b n‖) * (dmax ^ r / (r.factorial : ℝ)) =
        2 * (‖a n‖ + ‖b n‖) * dmax ^ r / (r.factorial : ℝ) by ring)]
    calc ∑ n : Fin N, _
        ≤ ∑ n : Fin N, 2 * (‖a n‖ + ‖b n‖) * dmax ^ r / (r.factorial : ℝ) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = normL1 * dmax ^ r / (r.factorial : ℝ) := by
          dsimp only [normL1]; rw [← Finset.sum_div, ← Finset.sum_mul]
  constructor
  · rw [← htarget_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hnorm_total
  · rw [← htarget_im, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hnorm_total

private lemma list_map_sum_eq_finset {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ n : Fin L.length, f (L.get n) := by
  rw [← List.sum_ofFn (f := fun n : Fin L.length => f (L.get n))]
  congr 1
  conv_lhs => rw [← List.ofFn_get L]
  rw [List.map_ofFn]
  rfl

/-- **Direct Graham–Vaaler Specialization of Bidirectional Frequency-Binned FFT**:
    shows that ONE complex DFT of length `M = 2 * halfM` simultaneously encloses BOTH
    `-gvBoxSumM σ H (exp t_j) boxes` (in `.re`) and `+gvBoxSumm σ H (exp t_j) boxes` (in `.im`)! -/
theorem gvBoxSum_bidir_fft_sound {σ H tc h dmax : ℝ} {M halfM r j : ℕ}
    (boxes : List Buthe.ZeroBox)
    (hhalf : 0 < halfM) (hM : M = 2 * halfM)
    (k : Fin boxes.length → ℤ) (δ : Fin boxes.length → ℝ)
    (hδ_eq : ∀ n : Fin boxes.length,
      δ n = (boxClampedMid H (boxes.get n) * h - 2 * Real.pi * (k n : ℝ) / (M : ℝ)) * (halfM : ℝ))
    (hδ_le : ∀ n : Fin boxes.length, |δ n| ≤ dmax)
    (hj : j ≤ 2 * halfM) :
    let γ : Fin boxes.length → ℝ := fun n => boxClampedMid H (boxes.get n)
    let a : Fin boxes.length → ℂ := fun n =>
      ((boxes.get n).multiplicity : ℂ) * (-gvKM_pos σ H ((1 / 2 : ℂ) + (γ n : ℂ) * I))
    let b : Fin boxes.length → ℂ := fun n =>
      ((boxes.get n).multiplicity : ℂ) * gvKm_pos σ H ((1 / 2 : ℂ) + (γ n : ℂ) * I)
    let tj : ℝ := tc + ((j : ℝ) - (halfM : ℝ)) * h
    let out : ℂ := fftBidirEval M halfM r tc γ a b k δ j
    let normL1 : ℝ := ∑ n : Fin boxes.length, 2 * (‖a n‖ + ‖b n‖)
    |out.re - (-gvBoxSumM σ H (Real.exp tj) boxes)| ≤ normL1 * dmax ^ r / (r.factorial : ℝ) ∧
    |out.im - gvBoxSumm σ H (Real.exp tj) boxes| ≤ normL1 * dmax ^ r / (r.factorial : ℝ) := by
  intro γ a b tj out normL1
  have ⟨hre, him⟩ := bidir_freq_binned_fft_sound (γ := γ) (a := a) (b := b)
    (k := k) (δ := δ) (r := r) (tc := tc) hhalf hM hδ_eq hδ_le hj
  have hsumM : 2 * ∑ n : Fin boxes.length, (a n * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)).re =
      -gvBoxSumM σ H (Real.exp tj) boxes := by
    unfold gvBoxSumM gvBoxTermM
    rw [Real.log_exp, ← mul_neg, list_map_sum_eq_finset, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [a, γ]
    rw [mul_assoc, mul_comm (-gvKM_pos _ _ _), ← mul_assoc, mul_neg, Complex.neg_re]
    simp [Complex.mul_re]; ring
  have hsumm : 2 * ∑ n : Fin boxes.length, (b n * Complex.exp (((γ n * tj : ℝ) : ℂ) * I)).re =
      gvBoxSumm σ H (Real.exp tj) boxes := by
    unfold gvBoxSumm gvBoxTermm
    rw [Real.log_exp, list_map_sum_eq_finset]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [b, γ]
    rw [mul_assoc, mul_comm (gvKm_pos _ _ _), ← mul_assoc]
    simp [Complex.mul_re]; ring
  rw [← hsumM, ← hsumm]
  exact ⟨hre, him⟩

/-! ### 3. Soundness of Local Static Floor, Degree-7 Bernstein Leaf & Screened Grid Checker -/

/-- Exact rational upper bound `e^(663/32) ≤ 995,536,026 = EXP_BASE_HALF_663_32`. -/
theorem exp_663_div_32_le : Real.exp (663 / 32 : ℝ) ≤ (EXP_BASE_HALF_663_32 : ℝ) := by
  have hsplit : Real.exp (663 / 32 : ℝ) = Real.exp 1 ^ 21 * Real.exp (-(9 / 32 : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have he_hi : Real.exp 1 ≤ 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp 1 ^ 21 ≤ (2718281829 / 1000000000 : ℝ) ^ 21 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he_hi 21
  have hsm := (abs_le.mp (exp_bound_small5 (x := -(9 / 32)) (by norm_num))).2
  norm_num at hsm
  rw [hsplit]
  have hmul : Real.exp 1 ^ 21 * Real.exp (-(9 / 32 : ℝ)) ≤
      (2718281829 / 1000000000 : ℝ) ^ 21 *
        (1 - 9 / 32 + (9 / 32) ^ 2 / 2 - (9 / 32) ^ 3 / 6 + (9 / 32) ^ 4 / 24 + (9 / 32) ^ 5 / 100) :=
    mul_le_mul hpow (by linarith) (Real.exp_pos _).le (by positivity)
  refine hmul.trans ?_
  unfold EXP_BASE_HALF_663_32
  norm_num

private lemma nat_mul_shiftRight30_add1_ge {a b : ℕ} {x y : ℝ}
    (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ (a : ℝ) / Q30R') (hy : y ≤ (b : ℝ) / Q30R') :
    x * y ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 30) 1 : ℕ) : ℝ) / Q30R' := by
  have hQ : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  have h2 := (nat_shiftRight_bounds (a * b) 30).2
  have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
  rw [hcast] at h2
  have hdiv := div_le_div_of_nonneg_right h2.le hQ.le
  have hxy : x * y ≤ ((a * b : ℕ) : ℝ) / Q30R' / Q30R' := by
    have := mul_le_mul hx hy hy0 (by positivity)
    exact this.trans_eq (by push_cast; ring)
  refine hxy.trans (hdiv.trans_eq ?_)
  rw [nat_add_eq, nat_mul_eq]; push_cast; rfl

private lemma nat_div_add1_ge_div {a d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((Nat.add (Nat.div a d) 1 : ℕ) : ℝ) := by
  have h2 := (nat_div_real_bounds a d hd).2
  change (a : ℝ) / (d : ℝ) ≤ ((a / d + 1 : ℕ) : ℝ)
  push_cast; linarith

/-- Soundness of pure-`Nat` `expHalfSqQ30`: bounds `exp (2 * u)` from above in `Q30`. -/
theorem expHalfSqQ30_sound {uQ30 : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hle : u ≤ (uQ30 : ℝ) / Q30R') :
    Real.exp (2 * u) ≤ (expHalfSqQ30 uQ30 : ℝ) / Q30R' := by
  have hQ : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  set u2 := Nat.add (Nat.shiftRight (Nat.mul uQ30 uQ30) 30) 1
  set u3 := Nat.add (Nat.shiftRight (Nat.mul u2 uQ30) 30) 1
  set u4 := Nat.add (Nat.shiftRight (Nat.mul u3 uQ30) 30) 1
  set u5 := Nat.add (Nat.shiftRight (Nat.mul u4 uQ30) 30) 1
  have hu2 : u ^ 2 ≤ (u2 : ℝ) / Q30R' := by
    rw [sq]; exact nat_mul_shiftRight30_add1_ge hu0 hu0 hle hle
  have hu3 : u ^ 3 ≤ (u3 : ℝ) / Q30R' := by
    rw [pow_succ]; exact nat_mul_shiftRight30_add1_ge (sq_nonneg u) hu0 hu2 hle
  have hu4 : u ^ 4 ≤ (u4 : ℝ) / Q30R' := by
    rw [pow_succ]; exact nat_mul_shiftRight30_add1_ge (pow_nonneg hu0 3) hu0 hu3 hle
  have hu5 : u ^ 5 ≤ (u5 : ℝ) / Q30R' := by
    rw [pow_succ]; exact nat_mul_shiftRight30_add1_ge (pow_nonneg hu0 4) hu0 hu4 hle
  have ht2 : u ^ 2 / 2 ≤ ((Nat.add (Nat.shiftRight u2 1) 1 : ℕ) : ℝ) / Q30R' := by
    have h1 := div_le_div_of_nonneg_right hu2 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := (nat_shiftRight_bounds u2 1).2
    have hc : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hc] at h2
    have h3 := div_le_div_of_nonneg_right h2.le hQ.le
    rw [div_right_comm] at h1
    refine h1.trans (h3.trans_eq ?_)
    rw [nat_add_eq]; push_cast; rfl
  have ht3 : u ^ 3 / 6 ≤ ((Nat.add (Nat.div u3 6) 1 : ℕ) : ℝ) / Q30R' := by
    have h1 := div_le_div_of_nonneg_right hu3 (by norm_num : (0 : ℝ) ≤ 6)
    rw [div_right_comm] at h1
    exact h1.trans (div_le_div_of_nonneg_right (nat_div_add1_ge_div (by decide : 0 < 6)) hQ.le)
  have ht4 : u ^ 4 / 24 ≤ ((Nat.add (Nat.div u4 24) 1 : ℕ) : ℝ) / Q30R' := by
    have h1 := div_le_div_of_nonneg_right hu4 (by norm_num : (0 : ℝ) ≤ 24)
    rw [div_right_comm] at h1
    exact h1.trans (div_le_div_of_nonneg_right (nat_div_add1_ge_div (by decide : 0 < 24)) hQ.le)
  have ht5 : u ^ 5 / 100 ≤ ((Nat.add (Nat.div u5 100) 1 : ℕ) : ℝ) / Q30R' := by
    have h1 := div_le_div_of_nonneg_right hu5 (by norm_num : (0 : ℝ) ≤ 100)
    rw [div_right_comm] at h1
    exact h1.trans (div_le_div_of_nonneg_right (nat_div_add1_ge_div (by decide : 0 < 100)) hQ.le)
  have hexp_u : Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 100 := by
    have h := (abs_le.mp (exp_bound_small5 (x := u) (by rw [abs_of_nonneg hu0]; exact hu1))).2
    rw [abs_of_nonneg hu0] at h; linarith
  set eu := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add Q30N uQ30)
    (Nat.add (Nat.shiftRight u2 1) 1)) (Nat.add (Nat.div u3 6) 1))
    (Nat.add (Nat.div u4 24) 1)) (Nat.add (Nat.div u5 100) 1)
  have heu : Real.exp u ≤ (eu : ℝ) / Q30R' := by
    have hQ1 : (1 : ℝ) = (Q30N : ℝ) / Q30R' := by unfold Q30N Q30R'; norm_num
    have heq : (eu : ℝ) / Q30R' =
        (Q30N : ℝ) / Q30R' + (uQ30 : ℝ) / Q30R' +
        ((Nat.add (Nat.shiftRight u2 1) 1 : ℕ) : ℝ) / Q30R' +
        ((Nat.add (Nat.div u3 6) 1 : ℕ) : ℝ) / Q30R' +
        ((Nat.add (Nat.div u4 24) 1 : ℕ) : ℝ) / Q30R' +
        ((Nat.add (Nat.div u5 100) 1 : ℕ) : ℝ) / Q30R' := by
      dsimp only [eu]; simp only [nat_add_eq]; push_cast; ring
    rw [heq]; linarith
  have h2u : Real.exp (2 * u) = Real.exp u * Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2u]
  exact nat_mul_shiftRight30_add1_ge (Real.exp_pos u).le (Real.exp_pos u).le heu heu

/-- **Soundness of Pure-`Nat` Per-Leaf Local Static Floor (`localStaticFloorQ`)**:
    for any `H > 0` and any `t ∈ [663/16, 663/16 + 4]` with `(t - 663/16)/4 ≤ uQ30 / 2^30`:
    `√(exp t) * (31416/10000 / H + 5 / H²) ≤ localStaticFloorQ H uQ30 / 2^30`. -/
theorem localStaticFloorQ_sound {H uQ30 : ℕ} {t : ℝ}
    (hH : 0 < H) (ht0 : 663 / 16 ≤ t) (ht1 : t ≤ 663 / 16 + 4)
    (hu : (t - 663 / 16) / 4 ≤ (uQ30 : ℝ) / Q30R') :
    Real.sqrt (Real.exp t) * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) ≤
      (localStaticFloorQ H uQ30 : ℝ) / Q30R' := by
  have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hQ : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  set u : ℝ := (t - 663 / 16) / 4
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hsq_eq : Real.sqrt (Real.exp t) = Real.exp (663 / 32 : ℝ) * Real.exp (2 * u) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
    congr 1; dsimp only [u]; ring
  have hsq_le : Real.sqrt (Real.exp t) ≤
      (EXP_BASE_HALF_663_32 : ℝ) * ((expHalfSqQ30 uQ30 : ℝ) / Q30R') := by
    rw [hsq_eq]
    exact mul_le_mul exp_663_div_32_le (expHalfSqQ30_sound hu0 hu1 hu) (Real.exp_pos _).le (by positivity)
  have hfac_eq : 31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2 =
      ((Nat.add (Nat.mul 31416 H) 50000 : ℕ) : ℝ) / ((Nat.mul 10000 (Nat.mul H H) : ℕ) : ℝ) := by
    simp only [nat_add_eq, nat_mul_eq]; push_cast; field_simp [hHR.ne']; ring
  rw [hfac_eq]
  have hden_pos : 0 < Nat.mul 10000 (Nat.mul H H) := Nat.mul_pos (by decide) (Nat.mul_pos hH hH)
  have hprod : Real.sqrt (Real.exp t) *
        (((Nat.add (Nat.mul 31416 H) 50000 : ℕ) : ℝ) / ((Nat.mul 10000 (Nat.mul H H) : ℕ) : ℝ)) ≤
      (((Nat.mul (Nat.mul EXP_BASE_HALF_663_32 (expHalfSqQ30 uQ30)) (Nat.add (Nat.mul 31416 H) 50000) : ℕ) : ℝ) /
        ((Nat.mul 10000 (Nat.mul H H) : ℕ) : ℝ)) / Q30R' := by
    have hm := mul_le_mul_of_nonneg_right hsq_le
      (by positivity : (0 : ℝ) ≤ ((Nat.add (Nat.mul 31416 H) 50000 : ℕ) : ℝ) / ((Nat.mul 10000 (Nat.mul H H) : ℕ) : ℝ))
    refine hm.trans_eq ?_
    simp only [nat_mul_eq]; push_cast; ring
  exact hprod.trans (div_le_div_of_nonneg_right (nat_div_add1_ge_div hden_pos) hQ.le)

/-- Exact soundness of division-free, bias-invariant `checkBernstein7Channel`. -/
theorem checkBernstein7Channel_sound {stQ padQ capQ v0 v1 v2 v3 v4 v5 v6 v7 : ℕ}
    (h : checkBernstein7Channel stQ padQ capQ v0 v1 v2 v3 v4 v5 v6 v7 = true) :
    let yHat : Fin 8 → ℝ := fun i => b30RVal (vec8 v0 v1 v2 v3 v4 v5 v6 v7 i)
    ∀ k : Fin 8, bern7Coeff yHat k + (stQ : ℝ) / Q30R' + (padQ : ℝ) / Q30R' ≤ (capQ : ℝ) / Q30R' := by
  intro yHat k
  have hQ : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  unfold checkBernstein7Channel at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hr07
    have hr07' : (Nat.ble (Nat.add v3 (Nat.add stQ padQ)) (Nat.add B_ROT capQ) &&
        Nat.ble (Nat.add v4 (Nat.add stQ padQ)) (Nat.add B_ROT capQ)) = true := by
      cases h0 : (Nat.ble (Nat.add v3 (Nat.add stQ padQ)) (Nat.add B_ROT capQ) &&
        Nat.ble (Nat.add v4 (Nat.add stQ padQ)) (Nat.add B_ROT capQ))
      · exact absurd (by rw [h0]; rfl) hr07
      · rfl
    simp only [Bool.and_eq_true, checkBern7Row] at hr07' h
    obtain ⟨hr0, hr7⟩ := hr07'
    obtain ⟨⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩ := h
    have hrow : ∀ {posSum negSum : ℕ},
        Nat.ble (Nat.add posSum (Nat.mul BERN7_DEN (Nat.add stQ padQ)))
          (Nat.add negSum (Nat.mul BERN7_DEN (Nat.add B_ROT capQ))) = true →
        ((posSum : ℝ) - (negSum : ℝ) - 529200 * (B_ROT : ℝ)) / (529200 * Q30R') +
          (stQ : ℝ) / Q30R' + (padQ : ℝ) / Q30R' ≤ (capQ : ℝ) / Q30R' := by
      intro posSum negSum hble
      have hN : posSum + 529200 * (stQ + padQ) ≤ negSum + 529200 * (B_ROT + capQ) := by
        simpa [BERN7_DEN, Nat.ble_eq, nat_add_eq, nat_mul_eq] using hble
      have hR : (posSum : ℝ) + 529200 * ((stQ : ℝ) + (padQ : ℝ)) ≤
          (negSum : ℝ) + 529200 * ((B_ROT : ℝ) + (capQ : ℝ)) := by exact_mod_cast hN
      have hd := div_le_div_of_nonneg_right (by linarith :
        (posSum : ℝ) - (negSum : ℝ) - 529200 * (B_ROT : ℝ) + 529200 * (stQ : ℝ) + 529200 * (padQ : ℝ) ≤
          529200 * (capQ : ℝ)) (by positivity : (0 : ℝ) ≤ 529200 * Q30R')
      refine le_trans ?_ (hd.trans_eq ?_)
      · field_simp [hQ.ne']; ring_nf; exact le_rfl
      · field_simp [hQ.ne']
    fin_cases k
    · have hR : (v3 : ℝ) + ((stQ : ℝ) + (padQ : ℝ)) ≤ (B_ROT : ℝ) + (capQ : ℝ) := by
        have hN : v3 + (stQ + padQ) ≤ B_ROT + capQ := by simpa [Nat.ble_eq, nat_add_eq] using hr0
        exact_mod_cast hN
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight]
      have hd := div_le_div_of_nonneg_right (by linarith :
        (v3 : ℝ) - (B_ROT : ℝ) + (stQ : ℝ) + (padQ : ℝ) ≤ (capQ : ℝ)) hQ.le
      refine le_trans ?_ hd
      field_simp [hQ.ne']; ring_nf; exact le_rfl
    · refine le_trans ?_ (hrow hr1)
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hQ.ne']; ring_nf; exact le_rfl
    · refine le_trans ?_ (hrow hr2)
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hQ.ne']; ring_nf; exact le_rfl
    · refine le_trans ?_ (hrow hr3)
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hQ.ne']; ring_nf; exact le_rfl
    · refine le_trans ?_ (hrow hr4)
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hQ.ne']; ring_nf; exact le_rfl
    · refine le_trans ?_ (hrow hr5)
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hQ.ne']; ring_nf; exact le_rfl
    · refine le_trans ?_ (hrow hr6)
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hQ.ne']; ring_nf; exact le_rfl
    · have hR : (v4 : ℝ) + ((stQ : ℝ) + (padQ : ℝ)) ≤ (B_ROT : ℝ) + (capQ : ℝ) := by
        have hN : v4 + (stQ + padQ) ≤ B_ROT + capQ := by simpa [Nat.ble_eq, nat_add_eq] using hr7
        exact_mod_cast hN
      simp only [bern7Coeff, bern7Mat, bern7MatInt, yHat, b30RVal, vec8, Fin.sum_univ_eight]
      have hd := div_le_div_of_nonneg_right (by linarith :
        (v4 : ℝ) - (B_ROT : ℝ) + (stQ : ℝ) + (padQ : ℝ) ≤ (capQ : ℝ)) hQ.le
      refine le_trans ?_ hd
      field_simp [hQ.ne']; ring_nf; exact le_rfl

/-- Midpoint grid coordinates on `[5304/128, 5602/128]` (`span = 149/64`) at depth `d`:
    `ptGridMid d j = 663/16 + (2*j + 1) * (149 / (128 * 2^d))`, spacing `ptGridStep d = 149 / (64 * 2^d)`. -/
def ptGridStep (d : ℕ) : ℝ := 149 / (64 * (2 : ℝ) ^ d)
def ptGridMid (d j : ℕ) : ℝ := 663 / 16 + (2 * (j : ℝ) + 1) * (149 / (128 * (2 : ℝ) ^ d))

private lemma ptGridMid_add_step (d j : ℕ) (m : ℕ) :
    ptGridMid d (j + m) = ptGridMid d j + (m : ℝ) * ptGridStep d := by
  unfold ptGridMid ptGridStep; push_cast; ring

private lemma ptGridMid_stencil (d j : ℕ) (hj : 3 ≤ j) (i : Fin 8) :
    ptGridMid d (j - 3 + i.1) = ptGridMid d j + ((i.1 : ℝ) - 3) * ptGridStep d := by
  unfold ptGridMid ptGridStep
  have hsub : ((j - 3 + i.1 : ℕ) : ℝ) = (j : ℝ) - 3 + (i.1 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hj]; push_cast; ring
  rw [hsub]; ring

private lemma cellRightUQ30_eq {d j : ℕ} (hd : d ≤ 21) :
    (ptGridMid d (j + 1) - 663 / 16) / 4 = (cellRightUQ30 d j : ℝ) / Q30R' := by
  unfold ptGridMid cellRightUQ30 Q30R'
  rw [add_sub_cancel_left, nat_shiftLeft_mul, nat_mul_eq, nat_add_eq, nat_mul_eq, nat_sub_eq]
  push_cast
  have hexp : 21 - d + (9 + d) = 30 := by omega
  have hpow : (2 : ℝ) ^ (21 - d) * (512 * (2 : ℝ) ^ d) = (2 : ℝ) ^ 30 := by
    rw [show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num, ← pow_add, ← pow_add, hexp]
  field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← hpow]
  ring

/-- **Soundness of Single Pointwise-Coupled Screened Cell (`checkPointwiseScreenedCell`)**:
    covers EVERY `t ∈ [ptGridMid d j, ptGridMid d (j + 1)]` whether Stage-1 linear screening
    OR Stage-2 degree-7 Bernstein refinement passed! -/
theorem checkPointwiseScreenedCell_sound
    {H d j linPadQ bern7PadQ capQ : ℕ} {fM fm : ℝ → ℝ} {D2 D8 eps : ℝ}
    {s0 s1 s2 s3 s4 s5 s6 s7 : ℕ × ℕ}
    (hH : 0 < H) (hd : d ≤ 21) (hj3 : 3 ≤ j) (hjhi : j + 1 < 2 ^ d)
    (hfM : ContDiff ℝ 8 fM) (hfm : ContDiff ℝ 8 fm)
    (hD2 : ∀ t ∈ Set.Icc (ptGridMid d j) (ptGridMid d (j + 1)),
      |iteratedDeriv 2 fM t| ≤ D2 ∧ |iteratedDeriv 2 fm t| ≤ D2)
    (hD8 : ∀ t ∈ Set.Icc (ptGridMid d j - 3 * ptGridStep d) (ptGridMid d j + 4 * ptGridStep d),
      |iteratedDeriv 8 fM t| ≤ D8 ∧ |iteratedDeriv 8 fm t| ≤ D8)
    (hgrid : ∀ i : Fin 8,
      let z := vec8 s0 s1 s2 s3 s4 s5 s6 s7 i
      |b30RVal z.1 - fM (ptGridMid d (j - 3 + i.1))| ≤ eps ∧
      |b30RVal z.2 - fm (ptGridMid d (j - 3 + i.1))| ≤ eps)
    (hlinPad : eps + D2 * (ptGridStep d) ^ 2 / 8 ≤ (linPadQ : ℝ) / Q30R')
    (hb7Pad : (8 / 5) * eps + D8 * (ptGridStep d) ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 ≤
      (bern7PadQ : ℝ) / Q30R')
    (hok : checkPointwiseScreenedCell H d j linPadQ bern7PadQ capQ s0 s1 s2 s3 s4 s5 s6 s7 = true) :
    ∀ t ∈ Set.Icc (ptGridMid d j) (ptGridMid d (j + 1)),
      Real.sqrt (Real.exp t) * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) + fM t ≤ (capQ : ℝ) / Q30R' ∧
      Real.sqrt (Real.exp t) * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) + fm t ≤ (capQ : ℝ) / Q30R' := by
  intro t ⟨htLo, htHi⟩
  have hQ : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  have hhpos : 0 < ptGridStep d := by unfold ptGridStep; positivity
  have hstep1 : ptGridMid d (j + 1) = ptGridMid d j + ptGridStep d := by
    simpa using ptGridMid_add_step d j 1
  -- Monotonicity of local static floor: `√(exp t) ≤ √(exp (ptGridMid d (j + 1)))`
  have hst_t : Real.sqrt (Real.exp t) * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) ≤
      (localStaticFloorQ H (cellRightUQ30 d j) : ℝ) / Q30R' := by
    have hmono : Real.sqrt (Real.exp t) ≤ Real.sqrt (Real.exp (ptGridMid d (j + 1))) :=
      Real.sqrt_le_sqrt (Real.exp_le_exp.mpr htHi)
    have hfac_nn : 0 ≤ 31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2 := by positivity
    have ht_lo663 : 663 / 16 ≤ ptGridMid d (j + 1) := by
      unfold ptGridMid
      linarith [show (0 : ℝ) ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * (149 / (128 * (2 : ℝ) ^ d)) by positivity]
    have ht_hi663 : ptGridMid d (j + 1) ≤ 663 / 16 + 4 := by
      unfold ptGridMid
      have hjR : (2 * ((j + 1 : ℕ) : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ d := by
        have hN : 2 * (j + 1) + 1 ≤ 2 * 2 ^ d := by omega
        exact_mod_cast hN
      have h1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (149 / (128 * (2 : ℝ) ^ d)) ≤
          (2 * (2 : ℝ) ^ d) * (149 / (128 * (2 : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_right hjR (by positivity)
      have h2 : (2 * (2 : ℝ) ^ d) * (149 / (128 * (2 : ℝ) ^ d)) = 149 / 64 := by
        field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]; ring
      linarith
    have hu_eq := cellRightUQ30_eq (j := j) hd
    exact (mul_le_mul_of_nonneg_right hmono hfac_nn).trans
      (localStaticFloorQ_sound hH ht_lo663 ht_hi663 hu_eq.le)
  set stQ := localStaticFloorQ H (cellRightUQ30 d j)
  unfold checkPointwiseScreenedCell at hok
  dsimp only at hok
  by_cases hlin : checkLinearCell stQ linPadQ capQ s3 s4 = true
  · -- Case 1: Stage-1 linear coarse screening passed!
    unfold checkLinearCell at hlin
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hlin
    obtain ⟨hM_lin, hm_lin⟩ := hlin
    have hmax_le : ∀ {a b : ℕ},
        (if a ≤ b then b else a) + (stQ + linPadQ) ≤ B_ROT + capQ →
        max (b30RVal a) (b30RVal b) + (stQ : ℝ) / Q30R' + (linPadQ : ℝ) / Q30R' ≤ (capQ : ℝ) / Q30R' := by
      intro a b hN
      have ha_le : a ≤ if a ≤ b then b else a := by
        split_ifs with hab
        · exact hab
        · exact le_rfl
      have hb_le : b ≤ if a ≤ b then b else a := by
        split_ifs with hab
        · exact le_rfl
        · omega
      have h1 : b30RVal a + (stQ : ℝ) / Q30R' + (linPadQ : ℝ) / Q30R' ≤ (capQ : ℝ) / Q30R' := by
        have haN : a + (stQ + linPadQ) ≤ B_ROT + capQ := Nat.le_trans (Nat.add_le_add_right ha_le _) hN
        have haR : (a : ℝ) + ((stQ : ℝ) + (linPadQ : ℝ)) ≤ (B_ROT : ℝ) + (capQ : ℝ) := by exact_mod_cast haN
        unfold b30RVal
        have hd := div_le_div_of_nonneg_right (by linarith :
          (a : ℝ) - (B_ROT : ℝ) + (stQ : ℝ) + (linPadQ : ℝ) ≤ (capQ : ℝ)) hQ.le
        refine le_trans ?_ hd; field_simp [hQ.ne']; ring_nf; exact le_rfl
      have h2 : b30RVal b + (stQ : ℝ) / Q30R' + (linPadQ : ℝ) / Q30R' ≤ (capQ : ℝ) / Q30R' := by
        have hbN : b + (stQ + linPadQ) ≤ B_ROT + capQ := Nat.le_trans (Nat.add_le_add_right hb_le _) hN
        have hbR : (b : ℝ) + ((stQ : ℝ) + (linPadQ : ℝ)) ≤ (B_ROT : ℝ) + (capQ : ℝ) := by exact_mod_cast hbN
        unfold b30RVal
        have hd := div_le_div_of_nonneg_right (by linarith :
          (b : ℝ) - (B_ROT : ℝ) + (stQ : ℝ) + (linPadQ : ℝ) ≤ (capQ : ℝ)) hQ.le
        refine le_trans ?_ hd; field_simp [hQ.ne']; ring_nf; exact le_rfl
      have hmax : max (b30RVal a) (b30RVal b) ≤ (capQ : ℝ) / Q30R' - (stQ : ℝ) / Q30R' - (linPadQ : ℝ) / Q30R' :=
        max_le (by linarith) (by linarith)
      linarith
    have hidx3 : j - 3 + 3 = j := by omega
    have hidx4 : j - 3 + 4 = j + 1 := by omega
    have hs3 : |b30RVal s3.1 - fM (ptGridMid d j)| ≤ eps ∧
        |b30RVal s3.2 - fm (ptGridMid d j)| ≤ eps := by
      have h := hgrid 3; dsimp only [vec8] at h; rw [show (3 : Fin 8).1 = 3 from rfl, hidx3] at h; exact h
    have hs4 : |b30RVal s4.1 - fM (ptGridMid d j + ptGridStep d)| ≤ eps ∧
        |b30RVal s4.2 - fm (ptGridMid d j + ptGridStep d)| ≤ eps := by
      have h := hgrid 4; dsimp only [vec8] at h; rw [show (4 : Fin 8).1 = 4 from rfl, hidx4, hstep1] at h; exact h
    have ht_in : t ∈ Set.Icc (ptGridMid d j) (ptGridMid d j + ptGridStep d) := ⟨htLo, by linarith⟩
    have hfM_enc := linear_noisy_upper_enclosure (hfM.of_le (by norm_num)) hhpos
      (fun u hu => (hD2 u ⟨hu.1, by linarith [hu.2]⟩).1) hs3.1 hs4.1 t ht_in
    have hfm_enc := linear_noisy_upper_enclosure (hfm.of_le (by norm_num)) hhpos
      (fun u hu => (hD2 u ⟨hu.1, by linarith [hu.2]⟩).2) hs3.2 hs4.2 t ht_in
    have hMb := hmax_le hM_lin
    have hmb := hmax_le hm_lin
    exact ⟨by linarith, by linarith⟩
  · -- Case 2: Stage-2 degree-7 Bernstein refinement passed!
    rw [Bool.eq_false_iff.mpr hlin] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, checkBernstein7Leaf, Bool.and_eq_true] at hok
    have hBM := checkBernstein7Channel_sound hok.1
    have hBm := checkBernstein7Channel_sound hok.2
    have hgridM : ∀ i : Fin 8,
        |b30RVal (vec8 s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1 i) -
          fM (ptGridMid d j + ((i.1 : ℝ) - 3) * ptGridStep d)| ≤ eps := by
      intro i
      rw [← ptGridMid_stencil d j hj3 i]
      have hi := (hgrid i).1
      fin_cases i <;> exact hi
    have hgridm : ∀ i : Fin 8,
        |b30RVal (vec8 s0.2 s1.2 s2.2 s3.2 s4.2 s5.2 s6.2 s7.2 i) -
          fm (ptGridMid d j + ((i.1 : ℝ) - 3) * ptGridStep d)| ≤ eps := by
      intro i
      rw [← ptGridMid_stencil d j hj3 i]
      have hi := (hgrid i).2
      fin_cases i <;> exact hi
    have ht_in : t ∈ Set.Icc (ptGridMid d j) (ptGridMid d j + ptGridStep d) := ⟨htLo, by linarith⟩
    have hfM_enc := bern7_noisy_upper_enclosure
      (M := (capQ : ℝ) / Q30R' - (stQ : ℝ) / Q30R' - (bern7PadQ : ℝ) / Q30R')
      hfM hhpos (fun u hu => (hD8 u hu).1) hgridM (fun k => by linarith [hBM k]) t ht_in
    have hfm_enc := bern7_noisy_upper_enclosure
      (M := (capQ : ℝ) / Q30R' - (stQ : ℝ) / Q30R' - (bern7PadQ : ℝ) / Q30R')
      hfm hhpos (fun u hu => (hD8 u hu).2) hgridm (fun k => by linarith [hBm k]) t ht_in
    exact ⟨by linarith, by linarith⟩

private lemma checkPointwiseScreenedLeavesAux_cell
    {H d linPadQ bern7PadQ capQ : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (j0 k : ℕ),
      checkPointwiseScreenedLeavesAux H d linPadQ bern7PadQ capQ j0 L = true →
      ∀ (hlt : k + 7 < L.length),
      checkPointwiseScreenedCell H d (j0 + k) linPadQ bern7PadQ capQ
        (L.get ⟨k, by omega⟩) (L.get ⟨k + 1, by omega⟩) (L.get ⟨k + 2, by omega⟩)
        (L.get ⟨k + 3, by omega⟩) (L.get ⟨k + 4, by omega⟩) (L.get ⟨k + 5, by omega⟩)
        (L.get ⟨k + 6, by omega⟩) (L.get ⟨k + 7, by omega⟩) = true := by
  intro L
  induction L with
  | nil => intro _ _ _ hlt; simp at hlt
  | cons s0 rest ih =>
    intro j0 k hok hlt
    match rest with
    | s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: tail =>
      simp only [checkPointwiseScreenedLeavesAux, Bool.and_eq_true] at hok
      cases k with
      | zero =>
        simpa [Nat.add_zero] using hok.1
      | succ k' =>
        have hlt' : k' + 7 < (s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: tail).length := by
          simp at hlt ⊢; omega
        have hrec := ih (Nat.add j0 1) k' hok.2 hlt'
        have hj_eq : Nat.add j0 1 + k' = j0 + (k' + 1) := by rw [nat_add_eq]; omega
        rw [hj_eq] at hrec
        exact hrec
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlt; omega

/-- **Master Soundness Theorem for `checkPointwiseScreenedLeaves` (`checkPointwiseLeaves_sound`)**:
    any smooth pair `(fM, fm)` enclosed on the `2^d`-point midpoint grid by `grid : List Z` within
    `eps` and passing `checkPointwiseScreenedLeaves H d linPadQ bern7PadQ capQ grid = true`
    satisfies the continuous pointwise-coupled local-floor bound at EVERY real
    `t ∈ [ptGridMid d 3, ptGridMid d (2^d - 4)]`! -/
theorem checkPointwiseLeaves_sound
    {H d linPadQ bern7PadQ capQ : ℕ} {fM fm : ℝ → ℝ} {D2 D8 eps : ℝ}
    {grid : List (ℕ × ℕ)}
    (hH : 0 < H) (hd : d ≤ 21) (hd3 : 3 ≤ d)
    (hfM : ContDiff ℝ 8 fM) (hfm : ContDiff ℝ 8 fm)
    (hD2 : ∀ t ∈ Set.Icc (ptGridMid d 3) (ptGridMid d (2 ^ d - 4)),
      |iteratedDeriv 2 fM t| ≤ D2 ∧ |iteratedDeriv 2 fm t| ≤ D2)
    (hD8 : ∀ t ∈ Set.Icc (ptGridMid d 0) (ptGridMid d (2 ^ d - 1)),
      |iteratedDeriv 8 fM t| ≤ D8 ∧ |iteratedDeriv 8 fm t| ≤ D8)
    (hgrid : ∀ idx : Fin grid.length,
      |b30RVal (grid.get idx).1 - fM (ptGridMid d idx.1)| ≤ eps ∧
      |b30RVal (grid.get idx).2 - fm (ptGridMid d idx.1)| ≤ eps)
    (hlinPad : eps + D2 * (ptGridStep d) ^ 2 / 8 ≤ (linPadQ : ℝ) / Q30R')
    (hb7Pad : (8 / 5) * eps + D8 * (ptGridStep d) ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 ≤
      (bern7PadQ : ℝ) / Q30R')
    (hok : checkPointwiseScreenedLeaves H d linPadQ bern7PadQ capQ grid = true) :
    ∀ t ∈ Set.Icc (ptGridMid d 3) (ptGridMid d (2 ^ d - 4)),
      Real.sqrt (Real.exp t) * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) + fM t ≤ (capQ : ℝ) / Q30R' ∧
      Real.sqrt (Real.exp t) * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) + fm t ≤ (capQ : ℝ) / Q30R' := by
  unfold checkPointwiseScreenedLeaves at hok
  split at hok
  · rename_i hlen_beq
    have hlen : grid.length = 2 ^ d := by
      have := Nat.eq_of_beq_eq_true hlen_beq
      simpa [Nat.shiftLeft_eq] using this
    have h2d : 8 ≤ 2 ^ d := by
      have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd3
      omega
    intro t ⟨htLo, htHi⟩
    have hhpos : 0 < ptGridStep d := by unfold ptGridStep; positivity
    set off : ℝ := (t - ptGridMid d 3) / ptGridStep d
    have hoff_nn : 0 ≤ off := div_nonneg (by linarith) hhpos.le
    have hoff_le : off ≤ ((2 ^ d - 7 : ℕ) : ℝ) := by
      dsimp only [off]
      rw [div_le_iff₀ hhpos]
      have hspan : ptGridMid d (2 ^ d - 4) = ptGridMid d 3 + ((2 ^ d - 7 : ℕ) : ℝ) * ptGridStep d := by
        have heq : 3 + (2 ^ d - 7) = 2 ^ d - 4 := by omega
        simpa [heq] using ptGridMid_add_step d 3 (2 ^ d - 7)
      linarith
    set k : ℕ := min (Nat.floor off) (2 ^ d - 8)
    have hk_lt : k + 7 < grid.length := by rw [hlen]; dsimp only [k]; omega
    have ht_in_cell : t ∈ Set.Icc (ptGridMid d (3 + k)) (ptGridMid d (3 + k + 1)) := by
      have hA : ptGridMid d (3 + k) = ptGridMid d 3 + (k : ℝ) * ptGridStep d := ptGridMid_add_step d 3 k
      have hB : ptGridMid d (3 + k + 1) = ptGridMid d 3 + ((k + 1 : ℕ) : ℝ) * ptGridStep d := by
        rw [show 3 + k + 1 = 3 + (k + 1) by omega]; exact ptGridMid_add_step d 3 (k + 1)
      have ht_off : t = ptGridMid d 3 + off * ptGridStep d := by
        dsimp only [off]; field_simp [hhpos.ne']; ring
      rw [hA, hB, ht_off]
      constructor
      · have hk_le : (k : ℝ) ≤ off := by
          have : k ≤ Nat.floor off := Nat.min_le_left _ _
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le hoff_nn)
        nlinarith
      · by_cases hfl : Nat.floor off ≤ 2 ^ d - 8
        · have hk_eq : k = Nat.floor off := Nat.min_eq_left hfl
          have hlt : off < ((k + 1 : ℕ) : ℝ) := by
            rw [hk_eq, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one off
          nlinarith
        · have hk_eq : k = 2 ^ d - 8 := Nat.min_eq_right (by omega)
          have hk1 : k + 1 = 2 ^ d - 7 := by omega
          rw [hk1]
          nlinarith
    have hcell := checkPointwiseScreenedLeavesAux_cell grid 3 k hok hk_lt
    have hD2_cell : ∀ u ∈ Set.Icc (ptGridMid d (3 + k)) (ptGridMid d (3 + k + 1)),
        |iteratedDeriv 2 fM u| ≤ D2 ∧ |iteratedDeriv 2 fm u| ≤ D2 := by
      intro u ⟨hu1, hu2⟩
      have hlo : ptGridMid d 3 ≤ ptGridMid d (3 + k) := by
        rw [ptGridMid_add_step]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hhi : ptGridMid d (3 + k + 1) ≤ ptGridMid d (2 ^ d - 4) := by
        unfold ptGridMid
        have hle : (3 + k + 1 : ℕ) ≤ 2 ^ d - 4 := by dsimp only [k]; omega
        have hR : ((3 + k + 1 : ℕ) : ℝ) ≤ ((2 ^ d - 4 : ℕ) : ℝ) := by exact_mod_cast hle
        have hpos : (0 : ℝ) < 149 / (128 * (2 : ℝ) ^ d) := by positivity
        nlinarith
      exact hD2 u ⟨le_trans hlo hu1, le_trans hu2 hhi⟩
    have hD8_cell : ∀ u ∈ Set.Icc (ptGridMid d (3 + k) - 3 * ptGridStep d)
        (ptGridMid d (3 + k) + 4 * ptGridStep d),
        |iteratedDeriv 8 fM u| ≤ D8 ∧ |iteratedDeriv 8 fm u| ≤ D8 := by
      intro u ⟨hu1, hu2⟩
      have hlo : ptGridMid d 0 ≤ ptGridMid d (3 + k) - 3 * ptGridStep d := by
        have hdiff : ptGridMid d (3 + k) - 3 * ptGridStep d = ptGridMid d 0 + (k : ℝ) * ptGridStep d := by
          unfold ptGridMid ptGridStep; push_cast; ring
        rw [hdiff]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hhi : ptGridMid d (3 + k) + 4 * ptGridStep d ≤ ptGridMid d (2 ^ d - 1) := by
        have h1 : ptGridMid d (3 + k) + 4 * ptGridStep d = ptGridMid d (k + 7) := by
          unfold ptGridMid ptGridStep; push_cast; ring
        rw [h1]; unfold ptGridMid
        have hle : k + 7 ≤ 2 ^ d - 1 := by omega
        have hR : ((k + 7 : ℕ) : ℝ) ≤ ((2 ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        have hpos : (0 : ℝ) < 149 / (128 * (2 : ℝ) ^ d) := by positivity
        nlinarith
      exact hD8 u ⟨le_trans hlo hu1, le_trans hu2 hhi⟩
    have hgrid_cell : ∀ i : Fin 8,
        let z := vec8 (grid.get ⟨k, by omega⟩) (grid.get ⟨k + 1, by omega⟩) (grid.get ⟨k + 2, by omega⟩)
          (grid.get ⟨k + 3, by omega⟩) (grid.get ⟨k + 4, by omega⟩) (grid.get ⟨k + 5, by omega⟩)
          (grid.get ⟨k + 6, by omega⟩) (grid.get ⟨k + 7, by omega⟩) i
        |b30RVal z.1 - fM (ptGridMid d (3 + k - 3 + i.1))| ≤ eps ∧
        |b30RVal z.2 - fm (ptGridMid d (3 + k - 3 + i.1))| ≤ eps := by
      intro i
      have hsub : 3 + k - 3 + i.1 = k + i.1 := by omega
      rw [hsub]
      fin_cases i
      · exact hgrid ⟨k, by omega⟩
      · exact hgrid ⟨k + 1, by omega⟩
      · exact hgrid ⟨k + 2, by omega⟩
      · exact hgrid ⟨k + 3, by omega⟩
      · exact hgrid ⟨k + 4, by omega⟩
      · exact hgrid ⟨k + 5, by omega⟩
      · exact hgrid ⟨k + 6, by omega⟩
      · exact hgrid ⟨k + 7, by omega⟩
    exact checkPointwiseScreenedCell_sound hH hd (by omega) (by dsimp only [k]; omega)
      hfM hfm hD2_cell hD8_cell hgrid_cell hlinPad hb7Pad hcell t ht_in_cell
  · contradiction

/-- Exact lower logarithmic coverage of the `d = 10` (`1,024`-point) grid with 3 guard points:
    `ptGridMid 10 3 ≤ log (10¹⁸)`. -/
theorem ptGrid_t3_le_log_1e18 : ptGridMid 10 3 ≤ Real.log ((10 ^ 18 : ℕ) : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hval : ptGridMid 10 3 = 41 + 58387 / 131072 := by unfold ptGridMid; norm_num
  rw [hval]
  have hsplit : Real.exp (41 + 58387 / 131072 : ℝ) = Real.exp 1 ^ 41 * Real.exp (58387 / 131072 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have he_hi : Real.exp 1 ≤ 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp 1 ^ 41 ≤ (2718281829 / 1000000000 : ℝ) ^ 41 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he_hi 41
  have hsm := (abs_le.mp (exp_bound_small5 (x := 58387 / 131072) (by norm_num))).2
  norm_num at hsm
  rw [hsplit]
  have hmul : Real.exp 1 ^ 41 * Real.exp (58387 / 131072 : ℝ) ≤
      (2718281829 / 1000000000 : ℝ) ^ 41 *
        (1 + 58387 / 131072 + (58387 / 131072) ^ 2 / 2 + (58387 / 131072) ^ 3 / 6 +
          (58387 / 131072) ^ 4 / 24 + (58387 / 131072) ^ 5 / 100) :=
    mul_le_mul hpow (by linarith) (Real.exp_pos _).le (by positivity)
  refine hmul.trans ?_
  norm_num

/-- Exact upper logarithmic coverage of the `d = 10` (`1,024`-point) grid with 3 guard points:
    `log (10¹⁹) ≤ ptGridMid 10 1020`. -/
theorem log_1e19_le_ptGrid_t1020 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ ptGridMid 10 1020 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hval : ptGridMid 10 1020 = 44 + (-(31763 / 131072)) := by unfold ptGridMid; norm_num
  rw [hval]
  have hsplit : Real.exp (44 + (-(31763 / 131072 : ℝ))) =
      Real.exp 1 ^ 44 * Real.exp (-(31763 / 131072 : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have he_lo : (2718281828 / 1000000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2718281828 / 1000000000 : ℝ) ^ 44 ≤ Real.exp 1 ^ 44 :=
    pow_le_pow_left₀ (by norm_num) he_lo 44
  have hsm := (abs_le.mp (exp_bound_small5 (x := -(31763 / 131072)) (by norm_num))).1
  norm_num at hsm
  rw [hsplit]
  have hmul : (2718281828 / 1000000000 : ℝ) ^ 44 *
        (1 - 31763 / 131072 + (31763 / 131072) ^ 2 / 2 - (31763 / 131072) ^ 3 / 6 +
          (31763 / 131072) ^ 4 / 24 - (31763 / 131072) ^ 5 / 100) ≤
      Real.exp 1 ^ 44 * Real.exp (-(31763 / 131072 : ℝ)) :=
    mul_le_mul hpow (by linarith) (by norm_num) (pow_nonneg (Real.exp_pos 1).le 44)
  refine le_trans ?_ hmul
  norm_num

private lemma ptGrid_t3_le_log_1e18_of_ge10 {d : ℕ} (hd : 10 ≤ d) :
    ptGridMid d 3 ≤ Real.log ((10 ^ 18 : ℕ) : ℝ) := by
  refine le_trans ?_ ptGrid_t3_le_log_1e18
  unfold ptGridMid
  have hpow : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by decide) hd
  have h1 : 149 / (128 * (2 : ℝ) ^ d) ≤ 149 / (128 * (2 : ℝ) ^ 10) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  nlinarith

private lemma log_1e19_le_ptGrid_end_of_ge10 {d : ℕ} (hd : 10 ≤ d) :
    Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ ptGridMid d (2 ^ d - 4) := by
  refine le_trans log_1e19_le_ptGrid_t1020 ?_
  unfold ptGridMid
  have hpow : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by decide) hd
  have h4 : 4 ≤ 2 ^ d := by
    have : 2 ^ 10 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd; omega
  have hsub : ((2 ^ d - 4 : ℕ) : ℝ) = (2 : ℝ) ^ d - 4 := by
    rw [Nat.cast_sub h4]; push_cast; rfl
  rw [hsub]
  have h1 : (2 * ((1020 : ℕ) : ℝ) + 1) * (149 / (128 * (2 : ℝ) ^ 10)) =
      149 / 64 - 7 * (149 / (128 * (2 : ℝ) ^ 10)) := by norm_num
  have h2 : (2 * ((2 : ℝ) ^ d - 4) + 1) * (149 / (128 * (2 : ℝ) ^ d)) =
      149 / 64 - 7 * (149 / (128 * (2 : ℝ) ^ d)) := by
    field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rw [h1, h2]
  have hle : 149 / (128 * (2 : ℝ) ^ d) ≤ 149 / (128 * (2 : ℝ) ^ 10) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  linarith

/-- **Direct Bridge into `Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_localFloor_OAI_RH`**:
    connects `checkPointwiseScreenedLeaves` (for ANY `H ∈ [2e10, 4e10]`, ANY `d ∈ [10, 21]`,
    and ANY `ValidWideZeroList 0 H boxes` whose oscillatory sums are grid-enclosed within `eps`
    by `grid`, e.g. from our verified batch evaluator or bidirectional interval FFT!) directly
    to `Buthe.PsiBoundOn (10^18) (10^19)`! -/
theorem psiBoundOn_1e18_1e19_of_pointwiseScreenedLeaves_OAI_RH
    {H d linPadQ bern7PadQ capQ : ℕ} {D2 D8 eps : ℝ}
    (hHLo : 20000000000 ≤ (H : ℝ)) (hHHi : (H : ℝ) ≤ 40000000000)
    (hd10 : 10 ≤ d) (hd21 : d ≤ 21)
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes)
    {grid : List (ℕ × ℕ)}
    (hcap : (capQ : ℝ) / Q30R' + gvMidErrConstWeighted (H : ℝ) boxes (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤
      9399 / 10000)
    (hD2 : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid (H : ℝ) b| ^ 2 *
        ‖gvKM_pos σ (H : ℝ) ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)‖).sum ≤ D2 ∧
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid (H : ℝ) b| ^ 2 *
        ‖gvKm_pos σ (H : ℝ) ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)‖).sum ≤ D2)
    (hD8 : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid (H : ℝ) b| ^ 8 *
        ‖gvKM_pos σ (H : ℝ) ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)‖).sum ≤ D8 ∧
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid (H : ℝ) b| ^ 8 *
        ‖gvKm_pos σ (H : ℝ) ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)‖).sum ≤ D8)
    (hgrid : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ∀ idx : Fin grid.length,
      |b30RVal (grid.get idx).1 - (-gvBoxSumM σ (H : ℝ) (Real.exp (ptGridMid d idx.1)) boxes)| ≤ eps ∧
      |b30RVal (grid.get idx).2 - gvBoxSumm σ (H : ℝ) (Real.exp (ptGridMid d idx.1)) boxes| ≤ eps)
    (hlinPad : eps + D2 * (ptGridStep d) ^ 2 / 8 ≤ (linPadQ : ℝ) / Q30R')
    (hb7Pad : (8 / 5) * eps + D8 * (ptGridStep d) ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 ≤
      (bern7PadQ : ℝ) / Q30R')
    (hok : checkPointwiseScreenedLeaves H d linPadQ bern7PadQ capQ grid = true) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  have hHpos : 0 < H := by
    have : (0 : ℝ) < (H : ℝ) := by linarith
    exact_mod_cast this
  refine psiBoundOn_1e18_1e19_pointwise_localFloor_OAI_RH hHLo hHHi hval fun x hxLo hxHi => ?_
  have hxPos : 0 < x := by norm_num at hxLo; linarith
  have hlogLo : ptGridMid d 3 ≤ Real.log x :=
    (ptGrid_t3_le_log_1e18_of_ge10 hd10).trans (Real.log_le_log (by positivity) hxLo.le)
  have hlogHi : Real.log x ≤ ptGridMid d (2 ^ d - 4) :=
    (Real.log_le_log hxPos hxHi).trans (log_1e19_le_ptGrid_end_of_ge10 hd10)
  have hlog_gt1 : 1 < Real.log x := by
    have h41 : (41 : ℝ) ≤ ptGridMid d 3 := by
      unfold ptGridMid
      linarith [show (0 : ℝ) ≤ (2 * ((3 : ℕ) : ℝ) + 1) * (149 / (128 * (2 : ℝ) ^ d)) by positivity]
    linarith
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log x)]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    have : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hlog_gt1.le
    linarith
  have ⟨hcdM2, hcdm2, hbd2⟩ := gvBoxSum_iteratedDeriv_bound σ (H : ℝ) boxes 2
  have ⟨hcdM8, hcdm8, hbd8⟩ := gvBoxSum_iteratedDeriv_bound σ (H : ℝ) boxes 8
  have ⟨hU, hD⟩ := checkPointwiseLeaves_sound hHpos hd21 (by omega)
    (hcdM8.of_le le_top) (hcdm8.of_le le_top)
    (fun t _ => ⟨(hbd2 t).1.trans (hD2 σ hσ1 hσ2).1, (hbd2 t).2.trans (hD2 σ hσ1 hσ2).2⟩)
    (fun t _ => ⟨(hbd8 t).1.trans (hD8 σ hσ1 hσ2).1, (hbd8 t).2.trans (hD8 σ hσ1 hσ2).2⟩)
    (hgrid σ hσ1 hσ2) hlinPad hb7Pad hok (Real.log x) ⟨hlogLo, hlogHi⟩
  rw [Real.exp_log hxPos] at hU hD
  have h5H2 : 0 ≤ Real.sqrt x * (5 / (H : ℝ) ^ 2) := by positivity
  constructor
  · linarith
  · have : Real.sqrt x * (31416 / 10000 / (H : ℝ)) ≤
        Real.sqrt x * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) := by linarith
    linarith

/-- **Direct Bridge into `Stage3BandlimitedEndToEnd.psiBoundOn_1e18_1e19_topBands96_scaled_pointwise_OAI_RH`**:
    at `H = 3.15 × 10¹⁰`, combines `topBands96_ok` (Q20 or Q80 scaled bands, `midErr ≤ 0.016064`)
    with `checkPointwiseScreenedLeaves` at `capQ ≤ PT_CAP_Q30` (`991,922,697 ≤ 9238/10000 * 2^30`)! -/
theorem psiBoundOn_1e18_1e19_topBands96_of_pointwiseScreenedLeaves_OAI_RH
    {s d linPadQ bern7PadQ capQ : ℕ} {D2 D8 eps : ℝ}
    (hs : 0 < s) (hd10 : 10 ≤ d) (hd21 : d ≤ 21) (hcap : capQ ≤ PT_CAP_Q30)
    {bs : List MidErrBand}
    (hgood : ∀ b ∈ bs, b.Good (1048576 * s))
    (hsum : bs.map MidErrBand.virtualBox = topBands96.map (scalePair s))
    (hval : ValidWideZeroList 0 31500000000
      ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat (1048576 * s))))
    {grid : List (ℕ × ℕ)}
    (hD2 : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      let boxes := (bs.flatMap MidErrBand.rows).map (wideBoxOfRat (1048576 * s))
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid ((31500000000 : ℕ) : ℝ) b| ^ 2 *
        ‖gvKM_pos σ ((31500000000 : ℕ) : ℝ) ((1 / 2 : ℂ) + (boxClampedMid ((31500000000 : ℕ) : ℝ) b : ℂ) * I)‖).sum ≤ D2 ∧
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid ((31500000000 : ℕ) : ℝ) b| ^ 2 *
        ‖gvKm_pos σ ((31500000000 : ℕ) : ℝ) ((1 / 2 : ℂ) + (boxClampedMid ((31500000000 : ℕ) : ℝ) b : ℂ) * I)‖).sum ≤ D2)
    (hD8 : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      let boxes := (bs.flatMap MidErrBand.rows).map (wideBoxOfRat (1048576 * s))
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid ((31500000000 : ℕ) : ℝ) b| ^ 8 *
        ‖gvKM_pos σ ((31500000000 : ℕ) : ℝ) ((1 / 2 : ℂ) + (boxClampedMid ((31500000000 : ℕ) : ℝ) b : ℂ) * I)‖).sum ≤ D8 ∧
      2 * (boxes.map fun b => (b.multiplicity : ℝ) * |boxClampedMid ((31500000000 : ℕ) : ℝ) b| ^ 8 *
        ‖gvKm_pos σ ((31500000000 : ℕ) : ℝ) ((1 / 2 : ℂ) + (boxClampedMid ((31500000000 : ℕ) : ℝ) b : ℂ) * I)‖).sum ≤ D8)
    (hgrid : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ∀ idx : Fin grid.length,
      let boxes := (bs.flatMap MidErrBand.rows).map (wideBoxOfRat (1048576 * s))
      |b30RVal (grid.get idx).1 - (-gvBoxSumM σ ((31500000000 : ℕ) : ℝ) (Real.exp (ptGridMid d idx.1)) boxes)| ≤ eps ∧
      |b30RVal (grid.get idx).2 - gvBoxSumm σ ((31500000000 : ℕ) : ℝ) (Real.exp (ptGridMid d idx.1)) boxes| ≤ eps)
    (hlinPad : eps + D2 * (ptGridStep d) ^ 2 / 8 ≤ (linPadQ : ℝ) / Q30R')
    (hb7Pad : (8 / 5) * eps + D8 * (ptGridStep d) ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 ≤
      (bern7PadQ : ℝ) / Q30R')
    (hok : checkPointwiseScreenedLeaves 31500000000 d linPadQ bern7PadQ capQ grid = true) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  have hlog0 : 0 ≤ Real.log ((10 ^ 19 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hlog44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ 44 := log_1e19_le_gv_tHi.trans (by norm_num)
  have hmid := gvMidErrConstWeighted_topBands96_scaled_le hs hlog0 hlog44 hgood hsum
  have hcap_le : (capQ : ℝ) / Q30R' ≤ 9238 / 10000 := by
    have h1 : (capQ : ℝ) ≤ (PT_CAP_Q30 : ℝ) := by exact_mod_cast hcap
    have h2 : (PT_CAP_Q30 : ℝ) / Q30R' ≤ 9238 / 10000 := by unfold PT_CAP_Q30 Q30R'; norm_num
    exact (div_le_div_of_nonneg_right h1 (by unfold Q30R'; positivity)).trans h2
  have hmid_le : (17248165 : ℝ) / Q30R' ≤ 161 / 10000 := by unfold Q30R'; norm_num
  exact psiBoundOn_1e18_1e19_of_pointwiseScreenedLeaves_OAI_RH
    (by norm_num) (by norm_num) hd10 hd21 hval (by linarith) hD2 hD8 hgrid hlinPad hb7Pad hok

/-! ### 4. Concrete Instantiated End-to-End Theorem on `(10¹⁸, 10¹⁹]` for `active300` -/

private lemma natDiff_val (a b : ℕ) : (natDiff a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natDiff
  by_cases h : b ≤ a
  · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
    have hR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    simp only [hb, ↓reduceIte, nat_sub_eq, Nat.cast_sub h]
    rw [abs_of_nonneg (by linarith)]
  · have hb : Nat.ble b a = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    have hlt : a ≤ b := by omega
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, nat_sub_eq, Nat.cast_sub hlt]
    rw [abs_of_nonpos (by linarith [(show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hlt)])]; ring

private lemma dotToBiasedQ30_approx {v : ℕ × ℕ} (hfit : fitsDotVal v = true) :
    |b30RVal (dotToBiasedQ30 v) - ((v.1 : ℝ) - (v.2 : ℝ)) / (2 : ℝ) ^ 59| ≤ 1 / Q30R' := by
  have hQ : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  unfold fitsDotVal at hfit
  have hlt : Nat.shiftRight (natDiff v.1 v.2) 29 < B_ROT := Nat.blt_eq.mp hfit
  unfold dotToBiasedQ30 b30RVal
  by_cases h : v.2 ≤ v.1
  · have hb : Nat.ble v.2 v.1 = true := Nat.ble_eq.mpr h
    simp only [hb, ↓reduceIte, nat_add_eq, nat_sub_eq]
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds (v.1 - v.2) 29
    rw [Nat.cast_sub h] at hs1 hs2
    have hcast29 : ((2 ^ 29 : ℕ) : ℝ) = (2 : ℝ) ^ 29 := by norm_num
    rw [hcast29] at hs1 hs2
    have heq : (((B_ROT + Nat.shiftRight (v.1 - v.2) 29 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' -
        ((v.1 : ℝ) - (v.2 : ℝ)) / (2 : ℝ) ^ 59 =
        (((Nat.shiftRight (v.1 - v.2) 29 : ℕ) : ℝ) - ((v.1 : ℝ) - (v.2 : ℝ)) / (2 : ℝ) ^ 29) / Q30R' := by
      unfold Q30R'; push_cast; ring
    rw [heq, abs_div, abs_of_pos hQ]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) hQ.le
  · have hb : Nat.ble v.2 v.1 = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    have hle : v.1 ≤ v.2 := by omega
    have hdiff_eq : natDiff v.1 v.2 = v.2 - v.1 := by unfold natDiff; simp [hb]
    rw [hdiff_eq] at hlt
    simp only [hb, Bool.false_eq_true, ↓reduceIte, nat_sub_eq]
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds (v.2 - v.1) 29
    rw [Nat.cast_sub hle] at hs1 hs2
    have hcast29 : ((2 ^ 29 : ℕ) : ℝ) = (2 : ℝ) ^ 29 := by norm_num
    rw [hcast29] at hs1 hs2
    have heq : (((B_ROT - Nat.shiftRight (v.2 - v.1) 29 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' -
        ((v.1 : ℝ) - (v.2 : ℝ)) / (2 : ℝ) ^ 59 =
        (-(((Nat.shiftRight (v.2 - v.1) 29 : ℕ) : ℝ) - ((v.2 : ℝ) - (v.1 : ℝ)) / (2 : ℝ) ^ 29)) / Q30R' := by
      rw [Nat.cast_sub (le_of_lt hlt)]; unfold Q30R'; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hQ]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) hQ.le

private lemma boxMid_simpleBox (b : Bracket) :
    boxMid (ZetaWindow.simpleBox b) = ((b.lo + b.hi : ℕ) : ℝ) / (2 : ℝ) ^ 81 := by
  unfold boxMid ZetaWindow.simpleBox ZetaWindow.q80; push_cast; ring

private lemma gamma96_val (b : Bracket) :
    ((gamma96 b : ℕ) : ℝ) / Q96R = boxMid (ZetaWindow.simpleBox b) := by
  rw [boxMid_simpleBox]; unfold gamma96 Q96R; rw [nat_shiftLeft_mul, nat_add_eq]; push_cast; ring

private lemma cn48ToB30_spec {x96 : ℕ} (hx : x96 ≤ 2 ^ 140) :
    |b30RVal (cn48ToB30 (cosSinPos48 x96)).1 - Real.cos ((x96 : ℝ) / Q96R)| ≤ 2 / Q30R' ∧
    |b30RVal (cn48ToB30 (cosSinPos48 x96)).2 - Real.sin ((x96 : ℝ) / Q96R)| ≤ 2 / Q30R' := by
  have ⟨hre, him⟩ := cosSinPos48_spec hx
  have hQ : Q48R = (2 : ℝ) ^ 18 * Q30R' := by unfold Q48R Q48 Q30R'; norm_num
  have hstep : ∀ (u : ℕ) (v : ℝ), |v| ≤ 1 → |n48Val u - v| ≤ 224 / Q48R →
      |b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF) - v| ≤ 2 / Q30R' := by
    intro u v hv huv
    have h224 : 224 / Q48R ≤ 1 / Q30R' := by rw [hQ]; unfold Q30R'; norm_num
    have hu_abs : |n48Val u| ≤ 2 := by
      linarith only [abs_sub_abs_le_abs_sub (n48Val u) v, hv, huv, h224,
        (show (1 : ℝ) / Q30R' ≤ 1 by unfold Q30R'; norm_num)]
    have hge_diff : B48_SHIFT18_DIFF ≤ Nat.shiftRight u 18 := by
      have hlo : (B48 : ℝ) - 2 * Q48R ≤ (u : ℝ) := by
        unfold n48Val B48R at hu_abs
        have := (abs_le.mp hu_abs).1; rw [le_div_iff₀ Q48R_pos] at this; linarith
      have hloN : B48 - 2 * Q48 ≤ u := by
        have h1 : (B48 : ℝ) - 2 * (Q48 : ℝ) ≤ (u : ℝ) := by unfold Q48R at hlo; linarith
        have hle : 2 * Q48 ≤ B48 := by unfold B48 Q48; decide
        have : ((B48 - 2 * Q48 : ℕ) : ℝ) ≤ (u : ℝ) := by rw [Nat.cast_sub hle]; push_cast; exact h1
        exact_mod_cast this
      rw [nat_shiftRight_div]
      have hconst : B48_SHIFT18_DIFF ≤ (B48 - 2 * Q48) / 2 ^ 18 := by
        unfold B48_SHIFT18_DIFF B_ROT B48 Q48; decide
      exact hconst.trans (Nat.div_le_div_right hloN)
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds u 18
    have hcast18 : ((2 ^ 18 : ℕ) : ℝ) = (2 : ℝ) ^ 18 := by norm_num
    rw [hcast18] at hs1 hs2
    have hdiff_eq : (B48_SHIFT18_DIFF : ℝ) + (B_ROT : ℝ) = (B48 : ℝ) / (2 : ℝ) ^ 18 := by
      unfold B48_SHIFT18_DIFF B_ROT B48; norm_num
    have hsub_val : b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF) =
        (((Nat.shiftRight u 18 : ℕ) : ℝ) - (B48 : ℝ) / (2 : ℝ) ^ 18) / Q30R' := by
      unfold b30RVal; rw [nat_sub_eq, Nat.cast_sub hge_diff]; linarith [hdiff_eq]
    have hclose : |b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF) - n48Val u| ≤ 1 / Q30R' := by
      rw [hsub_val]
      have hn : n48Val u = ((u : ℝ) / (2 : ℝ) ^ 18 - (B48 : ℝ) / (2 : ℝ) ^ 18) / Q30R' := by
        unfold n48Val B48R; rw [hQ]; ring
      rw [hn, ← sub_div, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
      exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) (by unfold Q30R'; positivity)
    linarith [abs_sub_le (b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF)) (n48Val u) v]
  dsimp only [cn48ToB30]
  exact ⟨hstep (cosSinPos48 x96).re (Real.cos ((x96 : ℝ) / Q96R)) (Real.abs_cos_le_one _) hre,
    hstep (cosSinPos48 x96).im (Real.sin ((x96 : ℝ) / Q96R)) (Real.abs_sin_le_one _) him⟩

private lemma map_cn48ToB30_approx_pt {bs : List Bracket} {t96 : ℕ} {tR : ℝ}
    (ht_eq : (t96 : ℝ) / Q96R = tR) (ht_le : tR ≤ 45)
    (hbs : ∀ b ∈ bs, boxMid (ZetaWindow.simpleBox b) ≤ 601) :
    List.Forall₂ (fun b z =>
      ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * tR : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
      bs (bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) t96) 96))) := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    refine List.Forall₂.cons ?_ (ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
    have hb601 := hbs b (List.mem_cons_self ..)
    set x96 := Nat.shiftRight (Nat.mul (gamma96 b) t96) 96
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds (gamma96 b * t96) 96
    have hcast96 : ((2 ^ 96 : ℕ) : ℝ) = Q96R := rfl
    rw [hcast96] at hs1 hs2
    have hprod_eq : ((gamma96 b * t96 : ℕ) : ℝ) / Q96R / Q96R = boxMid (ZetaWindow.simpleBox b) * tR := by
      rw [← gamma96_val b, ← ht_eq]; push_cast; ring
    have hang_err : |(x96 : ℝ) / Q96R - boxMid (ZetaWindow.simpleBox b) * tR| ≤ 1 / Q96R := by
      rw [← hprod_eq, ← sub_div, abs_div, abs_of_pos Q96R_pos]
      have : |((x96 : ℕ) : ℝ) - ((gamma96 b * t96 : ℕ) : ℝ) / Q96R| ≤ 1 := by
        dsimp only [x96]; rw [nat_mul_eq, abs_le]; constructor <;> linarith
      exact div_le_div_of_nonneg_right this Q96R_pos.le
    have hx96_le : x96 ≤ 2 ^ 140 := by
      have h1 : ((x96 : ℕ) : ℝ) / Q96R ≤ boxMid (ZetaWindow.simpleBox b) * tR + 1 / Q96R := by
        linarith [(abs_le.mp hang_err).2]
      have h2 : boxMid (ZetaWindow.simpleBox b) * tR ≤ 601 * 45 := by
        have ht_nn : 0 ≤ tR := by rw [← ht_eq]; positivity
        have hγ_nn : 0 ≤ boxMid (ZetaWindow.simpleBox b) := by rw [boxMid_simpleBox]; positivity
        nlinarith
      have h3 : ((x96 : ℕ) : ℝ) ≤ (boxMid (ZetaWindow.simpleBox b) * tR + 1 / Q96R) * Q96R := by
        rwa [div_le_iff₀ Q96R_pos] at h1
      have hq : (1 / Q96R) * Q96R = 1 := by field_simp [Q96R_pos.ne']
      rw [add_mul, hq] at h3
      have h4 : (601 * 45 : ℝ) * Q96R + 1 ≤ ((2 ^ 140 : ℕ) : ℝ) := by unfold Q96R; push_cast; norm_num
      have hbig : ((x96 : ℕ) : ℝ) ≤ ((2 ^ 140 : ℕ) : ℝ) := by nlinarith only [h3, h2, h4, Q96R_pos]
      exact_mod_cast hbig
    have ⟨hc, hs⟩ := cn48ToB30_spec hx96_le
    have hc2 : |Real.cos ((x96 : ℝ) / Q96R) - Real.cos (boxMid (ZetaWindow.simpleBox b) * tR)| ≤ 1 / Q96R :=
      (Real.abs_cos_sub_cos_le _ _).trans hang_err
    have hs2' : |Real.sin ((x96 : ℝ) / Q96R) - Real.sin (boxMid (ZetaWindow.simpleBox b) * tR)| ≤ 1 / Q96R :=
      (Real.abs_sin_sub_sin_le _ _).trans hang_err
    have hq96 : 1 / Q96R ≤ 1 / (2 * Q30R') := by unfold Q96R Q30R'; norm_num
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnorm := Complex.norm_le_abs_re_add_abs_im
      (b30RC (cn48ToB30 (cosSinPos48 x96)) -
        ((Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) +
         (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) * I))
    have hre1 : (b30RC (cn48ToB30 (cosSinPos48 x96)) -
        ((Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) +
         (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) * I)).re =
        b30RVal (cn48ToB30 (cosSinPos48 x96)).1 - Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) := by
      simp only [b30RC, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have him1 : (b30RC (cn48ToB30 (cosSinPos48 x96)) -
        ((Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) +
         (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) * I)).im =
        b30RVal (cn48ToB30 (cosSinPos48 x96)).2 - Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) := by
      simp only [b30RC, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre1, him1] at hnorm
    linarith only [hnorm, abs_sub_le (b30RVal (cn48ToB30 (cosSinPos48 x96)).1) (Real.cos ((x96 : ℝ) / Q96R))
      (Real.cos (boxMid (ZetaWindow.simpleBox b) * tR)),
      abs_sub_le (b30RVal (cn48ToB30 (cosSinPos48 x96)).2) (Real.sin ((x96 : ℝ) / Q96R))
      (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR)), hc, hs, hc2, hs2', hq96]

private lemma rotMulR_sound_pt {z w : ℕ × ℕ} {a b eps : ℝ}
    (heps : eps ≤ 1 / 100)
    (hz : ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ ≤ eps)
    (hw : ‖b30RC w - Complex.exp ((b : ℂ) * I)‖ ≤ 5 / Q30R') :
    ‖b30RC (rotMulR z w) - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R' := by
  have hzn : ‖b30RC z‖ ≤ 1 + eps := by
    have := norm_sub_norm_le (b30RC z) (Complex.exp ((a : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hwn : ‖b30RC w‖ ≤ 1 + 5 / Q30R' := by
    have := norm_sub_norm_le (b30RC w) (Complex.exp ((b : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hprod_err : ‖b30RC z * b30RC w - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ ≤ eps + 6 / Q30R' := by
    have hexp : Complex.exp (((a + b : ℝ) : ℂ) * I) =
        Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, show b30RC z * b30RC w - Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I) =
      b30RC z * (b30RC w - Complex.exp ((b : ℂ) * I)) +
      (b30RC z - Complex.exp ((a : ℂ) * I)) * Complex.exp ((b : ℂ) * I) by ring]
    calc ‖_‖ ≤ ‖b30RC z‖ * ‖b30RC w - Complex.exp ((b : ℂ) * I)‖ +
          ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ * ‖Complex.exp ((b : ℂ) * I)‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (1 + eps) * (5 / Q30R') + eps * 1 := by
            rw [Complex.norm_exp_ofReal_mul_I]
            exact add_le_add (mul_le_mul hzn hw (norm_nonneg _) (by linarith [norm_nonneg (b30RC z)]))
              (mul_le_mul_of_nonneg_right hz (by norm_num))
      _ ≤ eps + 6 / Q30R' := by nlinarith only [heps, (show (0 : ℝ) < Q30R' by unfold Q30R'; positivity)]
  have hprod_norm : ‖b30RC z * b30RC w‖ ≤ 2 := by
    rw [norm_mul]
    have hq : (5 : ℝ) / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
    nlinarith only [hzn, hwn, heps, hq, norm_nonneg (b30RC z), norm_nonneg (b30RC w)]
  have hB : (B_ROT : ℝ) = (2 : ℝ) ^ 32 := by unfold B_ROT; norm_num
  set reP := Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.shiftLeft (Nat.add z.2 w.2) 32)) (Nat.shiftLeft 1 62)
  set reN := Nat.add (Nat.mul z.2 w.2) (Nat.shiftLeft (Nat.add z.1 w.1) 32)
  set imP := Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.2) (Nat.mul z.2 w.1)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62)
  set imN := Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32
  have hre_id : (reP : ℝ) - (reN : ℝ) = (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).re + 4) := by
    simp only [reP, reN, b30RC, b30RVal, Complex.mul_re, nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]; push_cast; ring
  have him_id : (imP : ℝ) - (imN : ℝ) = (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).im + 4) := by
    simp only [imP, imN, b30RC, b30RVal, Complex.mul_im, nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]; push_cast; ring
  have hre_le : reN ≤ reP := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).re + 4) :=
      mul_nonneg (by positivity) (by linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hprod_norm)).1])
    exact Nat.cast_le (α := ℝ).mp (by linarith only [hre_id, h1])
  have him_le : imN ≤ imP := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).im + 4) :=
      mul_nonneg (by positivity) (by linarith [(abs_le.mp ((Complex.abs_im_le_norm _).trans hprod_norm)).1])
    exact Nat.cast_le (α := ℝ).mp (by linarith only [him_id, h1])
  have hround_step : ∀ (N : ℕ) (v : ℝ), (N : ℝ) = (2 : ℝ) ^ 60 * (v + 4) →
      |b30RVal (Nat.shiftRight N 30) - v| ≤ 1 / Q30R' := by
    intro N v hN
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds N 30
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hN, hcast] at hs1 hs2
    have hdiv : (2 : ℝ) ^ 60 * (v + 4) / Q30R' = Q30R' * v + (B_ROT : ℝ) := by unfold Q30R'; rw [hB]; ring
    rw [hdiv] at hs1 hs2
    unfold b30RVal
    have heq : (((Nat.shiftRight N 30 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' - v =
        (((Nat.shiftRight N 30 : ℕ) : ℝ) - (Q30R' * v + (B_ROT : ℝ))) / Q30R' := by
      field_simp [(by unfold Q30R'; positivity : Q30R' ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hs1, hs2])
      (by unfold Q30R'; positivity)
  have hround_re := hround_step (Nat.sub reP reN) (b30RC z * b30RC w).re (by rw [nat_sub_eq, Nat.cast_sub hre_le, hre_id])
  have hround_im := hround_step (Nat.sub imP imN) (b30RC z * b30RC w).im (by rw [nat_sub_eq, Nat.cast_sub him_le, him_id])
  have hround : ‖b30RC (rotMulR z w) - b30RC z * b30RC w‖ ≤ 2 / Q30R' := by
    have h := Complex.norm_le_abs_re_add_abs_im (b30RC (rotMulR z w) - b30RC z * b30RC w)
    have hre_eq : (b30RC (rotMulR z w) - b30RC z * b30RC w).re =
        b30RVal (Nat.shiftRight (Nat.sub reP reN) 30) - (b30RC z * b30RC w).re := rfl
    have him_eq : (b30RC (rotMulR z w) - b30RC z * b30RC w).im =
        b30RVal (Nat.shiftRight (Nat.sub imP imN) 30) - (b30RC z * b30RC w).im := rfl
    rw [hre_eq, him_eq] at h
    exact h.trans (by linarith only [hround_re, hround_im])
  have htri : ‖b30RC (rotMulR z w) - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ ≤
      ‖b30RC (rotMulR z w) - b30RC z * b30RC w‖ + ‖b30RC z * b30RC w - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (b30RC (rotMulR z w) - b30RC z * b30RC w)
      (b30RC z * b30RC w - Complex.exp (((a + b : ℝ) : ℂ) * I))
  linarith only [htri, hround, hprod_err]

private lemma rotMulL_sound_pt {z w : ℕ × ℕ} {a b eps : ℝ}
    (heps : eps ≤ 1 / 100)
    (hz : ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ ≤ eps)
    (hw : ‖b30RC w - Complex.exp ((b : ℂ) * I)‖ ≤ 5 / Q30R') :
    ‖b30RC (rotMulL z w) - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R' := by
  have hw_conj : ‖starRingEnd ℂ (b30RC w) - Complex.exp (((-b : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R' := by
    have hc : Complex.exp (((-b : ℝ) : ℂ) * I) = starRingEnd ℂ (Complex.exp ((b : ℂ) * I)) := by
      rw [← Complex.exp_conj]; congr 1; simp
    rw [hc, ← map_sub, Complex.norm_conj]; exact hw
  have hzn : ‖b30RC z‖ ≤ 1 + eps := by
    have := norm_sub_norm_le (b30RC z) (Complex.exp ((a : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hwn : ‖starRingEnd ℂ (b30RC w)‖ ≤ 1 + 5 / Q30R' := by
    rw [Complex.norm_conj]
    have := norm_sub_norm_le (b30RC w) (Complex.exp ((b : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  set prod := b30RC z * starRingEnd ℂ (b30RC w)
  have hprod_err : ‖prod - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ ≤ eps + 6 / Q30R' := by
    have hexp : Complex.exp (((a - b : ℝ) : ℂ) * I) =
        Complex.exp ((a : ℂ) * I) * Complex.exp (((-b : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, show prod - Complex.exp ((a : ℂ) * I) * Complex.exp (((-b : ℝ) : ℂ) * I) =
      b30RC z * (starRingEnd ℂ (b30RC w) - Complex.exp (((-b : ℝ) : ℂ) * I)) +
      (b30RC z - Complex.exp ((a : ℂ) * I)) * Complex.exp (((-b : ℝ) : ℂ) * I) by dsimp only [prod]; ring]
    calc ‖_‖ ≤ ‖b30RC z‖ * ‖starRingEnd ℂ (b30RC w) - Complex.exp (((-b : ℝ) : ℂ) * I)‖ +
          ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ * ‖Complex.exp (((-b : ℝ) : ℂ) * I)‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (1 + eps) * (5 / Q30R') + eps * 1 := by
            rw [Complex.norm_exp_ofReal_mul_I]
            exact add_le_add (mul_le_mul hzn hw_conj (norm_nonneg _) (by linarith [norm_nonneg (b30RC z)]))
              (mul_le_mul_of_nonneg_right hz (by norm_num))
      _ ≤ eps + 6 / Q30R' := by nlinarith only [heps, (show (0 : ℝ) < Q30R' by unfold Q30R'; positivity)]
  have hprod_norm : ‖prod‖ ≤ 2 := by
    dsimp only [prod]; rw [norm_mul]
    have hq : (5 : ℝ) / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
    nlinarith only [hzn, hwn, heps, hq, norm_nonneg (b30RC z), norm_nonneg (starRingEnd ℂ (b30RC w))]
  have hB : (B_ROT : ℝ) = (2 : ℝ) ^ 32 := by unfold B_ROT; norm_num
  set reP := Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.mul z.2 w.2)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62)
  set reN := Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32
  set imP := Nat.add (Nat.add (Nat.mul z.2 w.1) (Nat.shiftLeft (Nat.add z.1 w.2) 32)) (Nat.shiftLeft 1 62)
  set imN := Nat.add (Nat.mul z.1 w.2) (Nat.shiftLeft (Nat.add z.2 w.1) 32)
  have hre_id : (reP : ℝ) - (reN : ℝ) = (2 : ℝ) ^ 60 * (prod.re + 4) := by
    simp only [reP, reN, prod, b30RC, b30RVal, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]; push_cast; ring
  have him_id : (imP : ℝ) - (imN : ℝ) = (2 : ℝ) ^ 60 * (prod.im + 4) := by
    simp only [imP, imN, prod, b30RC, b30RVal, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]; push_cast; ring
  have hre_le : reN ≤ reP := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * (prod.re + 4) :=
      mul_nonneg (by positivity) (by linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hprod_norm)).1])
    exact Nat.cast_le (α := ℝ).mp (by linarith only [hre_id, h1])
  have him_le : imN ≤ imP := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * (prod.im + 4) :=
      mul_nonneg (by positivity) (by linarith [(abs_le.mp ((Complex.abs_im_le_norm _).trans hprod_norm)).1])
    exact Nat.cast_le (α := ℝ).mp (by linarith only [him_id, h1])
  have hround_step : ∀ (N : ℕ) (v : ℝ), (N : ℝ) = (2 : ℝ) ^ 60 * (v + 4) →
      |b30RVal (Nat.shiftRight N 30) - v| ≤ 1 / Q30R' := by
    intro N v hN
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds N 30
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hN, hcast] at hs1 hs2
    have hdiv : (2 : ℝ) ^ 60 * (v + 4) / Q30R' = Q30R' * v + (B_ROT : ℝ) := by unfold Q30R'; rw [hB]; ring
    rw [hdiv] at hs1 hs2
    unfold b30RVal
    have heq : (((Nat.shiftRight N 30 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' - v =
        (((Nat.shiftRight N 30 : ℕ) : ℝ) - (Q30R' * v + (B_ROT : ℝ))) / Q30R' := by
      field_simp [(by unfold Q30R'; positivity : Q30R' ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hs1, hs2])
      (by unfold Q30R'; positivity)
  have hround_re := hround_step (Nat.sub reP reN) prod.re (by rw [nat_sub_eq, Nat.cast_sub hre_le, hre_id])
  have hround_im := hround_step (Nat.sub imP imN) prod.im (by rw [nat_sub_eq, Nat.cast_sub him_le, him_id])
  have hround : ‖b30RC (rotMulL z w) - prod‖ ≤ 2 / Q30R' := by
    have h := Complex.norm_le_abs_re_add_abs_im (b30RC (rotMulL z w) - prod)
    have hre_eq : (b30RC (rotMulL z w) - prod).re =
        b30RVal (Nat.shiftRight (Nat.sub reP reN) 30) - prod.re := rfl
    have him_eq : (b30RC (rotMulL z w) - prod).im =
        b30RVal (Nat.shiftRight (Nat.sub imP imN) 30) - prod.im := rfl
    rw [hre_eq, him_eq] at h
    exact h.trans (by linarith only [hround_re, hround_im])
  have htri : ‖b30RC (rotMulL z w) - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ ≤
      ‖b30RC (rotMulL z w) - prod‖ + ‖prod - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (b30RC (rotMulL z w) - prod)
      (prod - Complex.exp (((a - b : ℝ) : ℂ) * I))
  linarith only [htri, hround, hprod_err]

private lemma dotReAux_exact_pt :
    ∀ (rots cs : List (ℕ × ℕ)) (accP accN : ℕ),
      rots.length = cs.length →
      let res := dotReAux rots cs accP accN
      ((res.1 : ℝ) - (res.2 : ℝ)) =
        ((accP : ℝ) - (accN : ℝ)) +
          (2 : ℝ) ^ 60 * (List.zipWith (fun z c => (b30RC z * b30CC c).re) rots cs).sum := by
  intro rots
  induction rots with
  | nil => intro cs accP accN hlen; cases cs with | nil => simp [dotReAux] | cons _ _ => simp at hlen
  | cons z zs ih =>
    intro cs accP accN hlen
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [dotReAux, List.zipWith_cons_cons, List.sum_cons]
      rw [ih cs' _ _ hlen]
      have hterm : ((Nat.add accP (Nat.add (Nat.mul z.1 c.1) (Nat.add (Nat.shiftLeft c.2 32) (Nat.shiftLeft z.2 30))) : ℕ) : ℝ) -
          ((Nat.add accN (Nat.add (Nat.mul z.2 c.2) (Nat.add (Nat.shiftLeft c.1 32) (Nat.shiftLeft z.1 30))) : ℕ) : ℝ) =
          ((accP : ℝ) - (accN : ℝ)) + (2 : ℝ) ^ 60 * (b30RC z * b30CC c).re := by
        simp only [b30RC, b30CC, b30RVal, b30CVal, Complex.mul_re, nat_add_eq, nat_mul_eq,
          nat_shiftLeft_mul, Q30R', B_ROT, B_C30]
        push_cast; ring
      rw [hterm]; ring

private def PTGVCoeffApproxM (σ H : ℝ) (b : Bracket) (z : ℕ × ℕ) : Prop :=
  14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧
  ‖b30CC z‖ ≤ 1 ∧
  ‖b30CC z - (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I))‖ ≤ 530 / Q30R'

private def PTGVCoeffApproxm (σ H : ℝ) (b : Bracket) (z : ℕ × ℕ) : Prop :=
  14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧
  ‖b30CC z‖ ≤ 1 ∧
  ‖b30CC z - gvKm_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 530 / Q30R'

private lemma checkRecip_sound_pt {g30 rP rN iP iN : ℕ}
    (hg14 : Nat.mul 14 Q30N ≤ g30)
    (hok :
      let reP := Nat.add (Nat.shiftRight rP 1) (Nat.shiftRight (Nat.mul iN g30) 30)
      let reN := Nat.add (Nat.shiftRight rN 1) (Nat.shiftRight (Nat.mul iP g30) 30)
      let imP := Nat.add (Nat.shiftRight iP 1) (Nat.shiftRight (Nat.mul rP g30) 30)
      let imN := Nat.add (Nat.shiftRight iN 1) (Nat.shiftRight (Nat.mul rN g30) 30)
      let errRe := natDiff reP (Nat.add reN Q30N)
      let errIm := natDiff imP imN
      let tol := Nat.add (Nat.shiftRight (Nat.mul g30 256) 30) 64
      (Nat.ble errRe tol && Nat.ble errIm tol) = true) :
    let g : ℝ := (g30 : ℝ) / Q30R'
    let w : ℂ := ⟨((rP : ℝ) - (rN : ℝ)) / Q30R', ((iP : ℝ) - (iN : ℝ)) / Q30R'⟩
    ‖w - 1 / ((1 / 2 : ℂ) + (g : ℂ) * I)‖ ≤ 525 / Q30R' := by
  intro g w
  have hQpos : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  have hQeq : (Q30N : ℝ) = Q30R' := by unfold Q30N Q30R'; norm_num
  have hg_ge14 : (14 : ℝ) ≤ g := by
    dsimp only [g]; rw [le_div_iff₀ hQpos]
    have h1 : ((14 * Q30N : ℕ) : ℝ) ≤ (g30 : ℝ) := by exact_mod_cast hg14
    push_cast at h1; rw [hQeq] at h1; linarith
  have hg_pos : 0 < g := by linarith
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨hRe_ok, hIm_ok⟩ := hok
  set reP := Nat.add (Nat.shiftRight rP 1) (Nat.shiftRight (Nat.mul iN g30) 30)
  set reN := Nat.add (Nat.shiftRight rN 1) (Nat.shiftRight (Nat.mul iP g30) 30)
  set imP := Nat.add (Nat.shiftRight iP 1) (Nat.shiftRight (Nat.mul rP g30) 30)
  set imN := Nat.add (Nat.shiftRight iN 1) (Nat.shiftRight (Nat.mul rN g30) 30)
  set tol := Nat.add (Nat.shiftRight (Nat.mul g30 256) 30) 64
  have htol_le : (tol : ℝ) ≤ 256 * g + 64 := by
    have h1 := (nat_shiftRight_bounds (g30 * 256) 30).1
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hcast] at h1
    have h2 : ((g30 * 256 : ℕ) : ℝ) / Q30R' = 256 * g := by dsimp only [g]; push_cast; ring
    rw [h2] at h1
    dsimp only [tol]; rw [nat_add_eq, nat_mul_eq]; push_cast; linarith
  have hshift1 : ∀ a b : ℕ, |(((Nat.shiftRight a 1 : ℕ) : ℝ) - ((Nat.shiftRight b 1 : ℕ) : ℝ)) -
      ((a : ℝ) - (b : ℝ)) / 2| ≤ 1 := fun a b => by
    have ⟨ha1, ha2⟩ := nat_shiftRight_bounds a 1
    have ⟨hb1, hb2⟩ := nat_shiftRight_bounds b 1
    have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at ha1 ha2 hb1 hb2; rw [abs_le]; constructor <;> linarith
  have hshift30 : ∀ a b : ℕ, |(((Nat.shiftRight (Nat.mul a g30) 30 : ℕ) : ℝ) -
      ((Nat.shiftRight (Nat.mul b g30) 30 : ℕ) : ℝ)) - ((a : ℝ) - (b : ℝ)) * g| ≤ 1 := fun a b => by
    have ⟨ha1, ha2⟩ := nat_shiftRight_bounds (a * g30) 30
    have ⟨hb1, hb2⟩ := nat_shiftRight_bounds (b * g30) 30
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hcast] at ha1 ha2 hb1 hb2
    have hae : ((a * g30 : ℕ) : ℝ) / Q30R' = (a : ℝ) * g := by dsimp only [g]; push_cast; ring
    have hbe : ((b * g30 : ℕ) : ℝ) / Q30R' = (b : ℝ) * g := by dsimp only [g]; push_cast; ring
    rw [hae] at ha1 ha2; rw [hbe] at hb1 hb2
    rw [nat_mul_eq, nat_mul_eq, abs_le]; constructor <;> linarith
  set s0 : ℂ := (1 / 2 : ℂ) + (g : ℂ) * I
  have hprod_re : (w * s0 - 1).re * Q30R' =
      ((rP : ℝ) - (rN : ℝ)) / 2 + ((iN : ℝ) - (iP : ℝ)) * g - Q30R' := by
    simp [w, s0]; field_simp [hQpos.ne']; ring
  have hprod_im : (w * s0 - 1).im * Q30R' =
      ((iP : ℝ) - (iN : ℝ)) / 2 + ((rP : ℝ) - (rN : ℝ)) * g := by
    simp [w, s0]; field_simp [hQpos.ne']; ring
  have hRe_nat : |(reP : ℝ) - ((reN : ℝ) + Q30R')| ≤ (tol : ℝ) := by
    have h1 : (natDiff reP (Nat.add reN Q30N) : ℝ) ≤ (tol : ℝ) := by exact_mod_cast hRe_ok
    rw [natDiff_val, nat_add_eq, Nat.cast_add, hQeq] at h1; exact h1
  have hIm_nat : |(imP : ℝ) - (imN : ℝ)| ≤ (tol : ℝ) := by
    have h1 : (natDiff imP imN : ℝ) ≤ (tol : ℝ) := by exact_mod_cast hIm_ok
    rw [natDiff_val] at h1; exact h1
  have hRe_err : |(w * s0 - 1).re| ≤ (256 * g + 66) / Q30R' := by
    rw [le_div_iff₀ hQpos, ← abs_of_pos hQpos, ← abs_mul, hprod_re]
    set d1 : ℝ := (((Nat.shiftRight rP 1 : ℕ) : ℝ) - ((Nat.shiftRight rN 1 : ℕ) : ℝ)) - ((rP : ℝ) - (rN : ℝ)) / 2
    set d2 : ℝ := (((Nat.shiftRight (Nat.mul iN g30) 30 : ℕ) : ℝ) -
        ((Nat.shiftRight (Nat.mul iP g30) 30 : ℕ) : ℝ)) - ((iN : ℝ) - (iP : ℝ)) * g
    have hdiff : ((rP : ℝ) - (rN : ℝ)) / 2 + ((iN : ℝ) - (iP : ℝ)) * g - Q30R' =
        ((reP : ℝ) - ((reN : ℝ) + Q30R')) - d1 - d2 := by
      dsimp only [reP, reN, d1, d2]; simp only [nat_add_eq]; push_cast; ring
    rw [hdiff]
    linarith only [abs_sub ((reP : ℝ) - ((reN : ℝ) + Q30R') - d1) d2,
      abs_sub ((reP : ℝ) - ((reN : ℝ) + Q30R')) d1, hRe_nat, htol_le, hshift1 rP rN, hshift30 iN iP]
  have hIm_err : |(w * s0 - 1).im| ≤ (256 * g + 66) / Q30R' := by
    rw [le_div_iff₀ hQpos, ← abs_of_pos hQpos, ← abs_mul, hprod_im]
    set d1 : ℝ := (((Nat.shiftRight iP 1 : ℕ) : ℝ) - ((Nat.shiftRight iN 1 : ℕ) : ℝ)) - ((iP : ℝ) - (iN : ℝ)) / 2
    set d2 : ℝ := (((Nat.shiftRight (Nat.mul rP g30) 30 : ℕ) : ℝ) -
        ((Nat.shiftRight (Nat.mul rN g30) 30 : ℕ) : ℝ)) - ((rP : ℝ) - (rN : ℝ)) * g
    have hdiff : ((iP : ℝ) - (iN : ℝ)) / 2 + ((rP : ℝ) - (rN : ℝ)) * g =
        ((imP : ℝ) - (imN : ℝ)) - d1 - d2 := by
      dsimp only [imP, imN, d1, d2]; simp only [nat_add_eq]; push_cast; ring
    rw [hdiff]
    linarith only [abs_sub ((imP : ℝ) - (imN : ℝ) - d1) d2,
      abs_sub ((imP : ℝ) - (imN : ℝ)) d1, hIm_nat, htol_le, hshift1 iP iN, hshift30 rP rN]
  have hnorm_prod : ‖w * s0 - 1‖ ≤ (512 * g + 132) / Q30R' := by
    linarith [Complex.norm_le_abs_re_add_abs_im (w * s0 - 1)]
  have hs0_ge : g ≤ ‖s0‖ := by
    have h := Complex.abs_im_le_norm s0; have him : s0.im = g := by simp [s0]
    rw [him, abs_of_pos hg_pos] at h; exact h
  have hs0_ne : s0 ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show w - 1 / s0 = (w * s0 - 1) / s0 by field_simp [hs0_ne], norm_div]
  calc ‖w * s0 - 1‖ / ‖s0‖
      ≤ ((512 * g + 132) / Q30R') / g := div_le_div₀ (by positivity) hnorm_prod hg_pos hs0_ge
    _ = (512 + 132 / g) / Q30R' := by field_simp [hg_pos.ne', hQpos.ne']
    _ ≤ 525 / Q30R' := by
        refine div_le_div_of_nonneg_right ?_ hQpos.le
        have : 132 / g ≤ 132 / 14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hg_ge14
        linarith

private lemma checkGVCoeffList_sound_pt {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∀ (bs : List Bracket) (cMs cms : List (ℕ × ℕ)),
      checkGVCoeffList bs cMs cms = true →
      List.Forall₂ (PTGVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) bs cMs ∧
      List.Forall₂ (PTGVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) bs cms := by
  have hsplitNeg : ∀ x : ℕ,
      ((if Nat.ble x B_C30 then Nat.sub B_C30 x else 0 : ℕ) : ℝ) -
        ((if Nat.ble x B_C30 then 0 else Nat.sub x B_C30 : ℕ) : ℝ) = -((x : ℝ) - (B_C30 : ℝ)) := fun x => by
    by_cases h : x ≤ B_C30
    · simp only [Nat.ble_eq.mpr h, ↓reduceIte, Nat.cast_zero, sub_zero, nat_sub_eq, Nat.cast_sub h]; ring
    · have hle : B_C30 ≤ x := by omega
      simp only [Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht), Bool.false_eq_true, ↓reduceIte,
        Nat.cast_zero, zero_sub, nat_sub_eq, Nat.cast_sub hle]
  have hsplitPos : ∀ x : ℕ,
      ((if Nat.ble B_C30 x then Nat.sub x B_C30 else 0 : ℕ) : ℝ) -
        ((if Nat.ble B_C30 x then 0 else Nat.sub B_C30 x : ℕ) : ℝ) = (x : ℝ) - (B_C30 : ℝ) := fun x => by
    by_cases h : B_C30 ≤ x
    · simp only [Nat.ble_eq.mpr h, ↓reduceIte, Nat.cast_zero, sub_zero, nat_sub_eq, Nat.cast_sub h]
    · have hle : x ≤ B_C30 := by omega
      simp only [Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht), Bool.false_eq_true, ↓reduceIte,
        Nat.cast_zero, zero_sub, nat_sub_eq, Nat.cast_sub hle]; ring
  have hone : ∀ {b : Bracket} {cM cm : ℕ × ℕ}, checkOneGVCoeff b cM cm = true →
      PTGVCoeffApproxM σ ((31500000000 : ℕ) : ℝ) b cM ∧
      PTGVCoeffApproxm σ ((31500000000 : ℕ) : ℝ) b cm := by
    intro b cM cm hok
    unfold checkOneGVCoeff at hok; dsimp only at hok
    set g30 := Nat.shiftRight (Nat.add b.lo b.hi) 51
    by_cases hgr : (Nat.blt g30 (Nat.mul 14 Q30N) || Nat.blt (Nat.mul 600 Q30N) g30) = true
    · rw [hgr] at hok; simp at hok
    · rw [Bool.eq_false_iff.mpr hgr] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hfits : (!VerifiedBatch.fits cM || !VerifiedBatch.fits cm) = true
      · rw [hfits] at hok; simp at hok
      · rw [Bool.eq_false_iff.mpr hfits] at hok
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        have hg14 : Nat.mul 14 Q30N ≤ g30 := by
          have : ¬ (g30 < Nat.mul 14 Q30N ∨ Nat.mul 600 Q30N < g30) := by
            simpa [Bool.or_eq_true, Nat.blt_eq] using hgr
          omega
        have hg600 : g30 ≤ Nat.mul 600 Q30N := by
          have : ¬ (g30 < Nat.mul 14 Q30N ∨ Nat.mul 600 Q30N < g30) := by
            simpa [Bool.or_eq_true, Nat.blt_eq] using hgr
          omega
        have hQpos : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
        have hQeq : (Q30N : ℝ) = Q30R' := by unfold Q30N Q30R'; norm_num
        set γ : ℝ := boxMid (ZetaWindow.simpleBox b)
        set g : ℝ := (g30 : ℝ) / Q30R'
        have hg_bounds : 0 ≤ γ - g ∧ γ - g ≤ 1 / Q30R' := by
          have ⟨h1, h2⟩ := nat_shiftRight_bounds (b.lo + b.hi) 51
          have hcast51 : ((2 ^ 51 : ℕ) : ℝ) = (2 : ℝ) ^ 51 := by norm_num
          rw [hcast51] at h1 h2
          have hγeq : γ = (((b.lo + b.hi : ℕ) : ℝ) / (2 : ℝ) ^ 51) / Q30R' := by
            dsimp only [γ]; rw [boxMid_simpleBox]; unfold Q30R'; ring
          rw [hγeq]; dsimp only [g, g30]; rw [nat_add_eq]
          constructor
          · have := div_le_div_of_nonneg_right h1 hQpos.le; linarith
          · have := div_le_div_of_nonneg_right h2.le hQpos.le; rw [add_div] at this; linarith
        have hg_ge14 : (14 : ℝ) ≤ g := by
          dsimp only [g]; rw [le_div_iff₀ hQpos]
          have : ((14 * Q30N : ℕ) : ℝ) ≤ (g30 : ℝ) := by exact_mod_cast hg14
          push_cast at this; rw [hQeq] at this; linarith
        have hg_le600 : g ≤ 600 := by
          dsimp only [g]; rw [div_le_iff₀ hQpos]
          have : (g30 : ℝ) ≤ ((600 * Q30N : ℕ) : ℝ) := by exact_mod_cast hg600
          push_cast at this; rw [hQeq] at this; linarith
        have hγ_ge14 : (14 : ℝ) ≤ γ := by linarith [hg_bounds.1]
        have hγ_le601 : γ ≤ 601 := by
          have hq : 1 / Q30R' ≤ 1 := by unfold Q30R'; norm_num
          linarith [hg_bounds.2]
        set s0 : ℂ := (1 / 2 : ℂ) + (g : ℂ) * I
        set s  : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
        have hs0_ge14 : (14 : ℝ) ≤ ‖s0‖ := by
          have h := Complex.abs_im_le_norm s0; have him : s0.im = g := by simp [s0]
          rw [him, abs_of_pos (by linarith)] at h; linarith
        have hs_ge14 : (14 : ℝ) ≤ ‖s‖ := by
          have h := Complex.abs_im_le_norm s; have him : s.im = γ := by simp [s]
          rw [him, abs_of_pos (by linarith)] at h; linarith
        have hs0_ne : s0 ≠ 0 := norm_pos_iff.mp (by linarith)
        have hs_ne : s ≠ 0 := norm_pos_iff.mp (by linarith)
        have hinv_diff : ‖1 / s0 - 1 / s‖ ≤ 1 / Q30R' := by
          have hdiff : 1 / s0 - 1 / s = ((γ - g : ℝ) : ℂ) * I / (s0 * s) := by
            have : s - s0 = ((γ - g : ℝ) : ℂ) * I := by dsimp only [s, s0]; push_cast; ring
            rw [← this]; field_simp [hs0_ne, hs_ne]
          rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hg_bounds.1, Complex.norm_I, mul_one]
          calc (γ - g) / (‖s0‖ * ‖s‖)
              ≤ (1 / Q30R') / (14 * 14) := div_le_div₀ (by positivity) hg_bounds.2 (by norm_num) (by nlinarith)
            _ ≤ 1 / Q30R' := by
                rw [div_le_iff₀ (by norm_num)]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hQpos.le]
        have hs_leH : ‖s‖ ≤ ((31500000000 : ℕ) : ℝ) / 50 := by
          have hreim := Complex.norm_le_abs_re_add_abs_im s
          have hre : s.re = 1 / 2 := by simp [s]
          have him : s.im = γ := by simp [s]
          rw [hre, him, abs_of_pos (by norm_num), abs_of_pos (by linarith)] at hreim
          push_cast; linarith
        have ⟨hKM_inv, hKm_inv⟩ := norm_gvK_pos_sub_inv_le hσ0 hσ2 (by norm_num) hs_ne hs_leH
        have h55H : (55 : ℝ) / ((31500000000 : ℕ) : ℝ) ≤ 2 / Q30R' := by unfold Q30R'; norm_num
        have h63H : (63 : ℝ) / ((31500000000 : ℕ) : ℝ) ≤ 3 / Q30R' := by unfold Q30R'; norm_num
        have hM_rec := checkRecip_sound_pt hg14 (Bool.and_eq_true_iff.mpr hok.1)
        have hm_rec := checkRecip_sound_pt hg14 (Bool.and_eq_true_iff.mpr hok.2)
        have hwM_eq : (⟨(((if Nat.ble cM.1 B_C30 then Nat.sub B_C30 cM.1 else 0 : ℕ) : ℝ) -
              ((if Nat.ble cM.1 B_C30 then 0 else Nat.sub cM.1 B_C30 : ℕ) : ℝ)) / Q30R',
              (((if Nat.ble cM.2 B_C30 then Nat.sub B_C30 cM.2 else 0 : ℕ) : ℝ) -
              ((if Nat.ble cM.2 B_C30 then 0 else Nat.sub cM.2 B_C30 : ℕ) : ℝ)) / Q30R'⟩ : ℂ) = -b30CC cM := by
          apply Complex.ext <;> simp only [b30CC, b30CVal, Complex.neg_re, Complex.neg_im] <;> rw [hsplitNeg, neg_div]
        have hwm_eq : (⟨(((if Nat.ble B_C30 cm.1 then Nat.sub cm.1 B_C30 else 0 : ℕ) : ℝ) -
              ((if Nat.ble B_C30 cm.1 then 0 else Nat.sub B_C30 cm.1 : ℕ) : ℝ)) / Q30R',
              (((if Nat.ble B_C30 cm.2 then Nat.sub cm.2 B_C30 else 0 : ℕ) : ℝ) -
              ((if Nat.ble B_C30 cm.2 then 0 else Nat.sub B_C30 cm.2 : ℕ) : ℝ)) / Q30R'⟩ : ℂ) = b30CC cm := by
          apply Complex.ext <;> simp only [b30CC, b30CVal] <;> rw [hsplitPos]
        dsimp only at hM_rec hm_rec
        rw [hwM_eq] at hM_rec; rw [hwm_eq] at hm_rec
        change ‖-b30CC cM - 1 / s0‖ ≤ 525 / Q30R' at hM_rec
        change ‖b30CC cm - 1 / s0‖ ≤ 525 / Q30R' at hm_rec
        have hM_err : ‖b30CC cM - (-gvKM_pos σ ((31500000000 : ℕ) : ℝ) s)‖ ≤ 530 / Q30R' := by
          rw [show b30CC cM - (-gvKM_pos σ ((31500000000 : ℕ) : ℝ) s) =
            -((-b30CC cM) - gvKM_pos σ ((31500000000 : ℕ) : ℝ) s) by ring, norm_neg]
          have htri1 := norm_add_le ((-b30CC cM) - 1 / s0) (1 / s0 - gvKM_pos σ ((31500000000 : ℕ) : ℝ) s)
          have htri2 := norm_add_le (1 / s0 - 1 / s) (1 / s - gvKM_pos σ ((31500000000 : ℕ) : ℝ) s)
          rw [sub_add_sub_cancel] at htri1 htri2; rw [norm_sub_rev] at hKM_inv; linarith
        have hm_err : ‖b30CC cm - gvKm_pos σ ((31500000000 : ℕ) : ℝ) s‖ ≤ 530 / Q30R' := by
          have htri1 := norm_add_le (b30CC cm - 1 / s0) (1 / s0 - gvKm_pos σ ((31500000000 : ℕ) : ℝ) s)
          have htri2 := norm_add_le (1 / s0 - 1 / s) (1 / s - gvKm_pos σ ((31500000000 : ℕ) : ℝ) s)
          rw [sub_add_sub_cancel] at htri1 htri2; rw [norm_sub_rev] at hKm_inv; linarith
        have h1s0 : ‖(1 : ℂ) / s0‖ ≤ 1 / 14 := by
          rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by norm_num) hs0_ge14
        have h530 : (530 : ℝ) / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
        have hM_norm : ‖b30CC cM‖ ≤ 1 := by
          have h1 := norm_sub_norm_le (-b30CC cM) (1 / s0); rw [norm_neg] at h1; linarith
        have hm_norm : ‖b30CC cm‖ ≤ 1 := by
          have h1 := norm_sub_norm_le (b30CC cm) (1 / s0); linarith
        exact ⟨⟨hγ_ge14, hγ_le601, hM_norm, hM_err⟩, ⟨hγ_ge14, hγ_le601, hm_norm, hm_err⟩⟩
  intro bs
  induction bs with
  | nil => intro cMs cms h; cases cMs <;> cases cms <;> simp [checkGVCoeffList] at h ⊢
  | cons b rest ih =>
    intro cMs cms h
    cases cMs with
    | nil => simp [checkGVCoeffList] at h
    | cons m ms =>
      cases cms with
      | nil => simp [checkGVCoeffList] at h
      | cons p ps =>
        simp only [checkGVCoeffList, Bool.and_eq_true] at h
        have ⟨hM0, hm0⟩ := hone h.1
        have ⟨hM1, hm1⟩ := ih ms ps h.2
        exact ⟨List.Forall₂.cons hM0 hM1, List.Forall₂.cons hm0 hm1⟩

private lemma dotRe_gv_approx_pt {σ t eps : ℝ} {bs : List Bracket} {rots cMs cms : List (ℕ × ℕ)}
    (hlen : bs.length ≤ 300) (heps : eps ≤ 100 / Q30R')
    (hrot : List.Forall₂ (fun b z =>
      ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * t : ℝ) : ℂ) * I)‖ ≤ eps) bs rots)
    (hM : List.Forall₂ (PTGVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) bs cMs)
    (hm : List.Forall₂ (PTGVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) bs cms) :
    let H : ℝ := (31500000000 : ℕ)
    let vM := dotReAux rots cMs 0 0
    let vm := dotReAux rots cms 0 0
    |((vM.1 : ℝ) - (vM.2 : ℝ)) / (2 : ℝ) ^ 59 -
      (-gvBoxSumM σ H (Real.exp t) (bs.map ZetaWindow.simpleBox))| ≤ 1 / 2000 ∧
    |((vm.1 : ℝ) - (vm.2 : ℝ)) / (2 : ℝ) ^ 59 -
      gvBoxSumm σ H (Real.exp t) (bs.map ZetaWindow.simpleBox)| ≤ 1 / 2000 := by
  intro H vM vm
  have hgen : ∀ (cs : List (ℕ × ℕ)) (K : ℂ → ℂ)
      (hC : List.Forall₂ (fun b z => 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧
        boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧ ‖b30CC z‖ ≤ 1 ∧
        ‖b30CC z - K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 530 / Q30R') bs cs),
      |(((dotReAux rots cs 0 0).1 : ℝ) - ((dotReAux rots cs 0 0).2 : ℝ)) / (2 : ℝ) ^ 59 -
        2 * ((bs.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum| ≤ 1 / 2000 := by
    intro cs K hC
    have hex := dotReAux_exact_pt rots cs 0 0 (hrot.length_eq.symm.trans hC.length_eq)
    dsimp only at hex; simp only [Nat.cast_zero, sub_zero, zero_add] at hex
    have hdiv : (((dotReAux rots cs 0 0).1 : ℝ) - ((dotReAux rots cs 0 0).2 : ℝ)) / (2 : ℝ) ^ 59 =
        2 * (List.zipWith (fun z c => (b30RC z * b30CC c).re) rots cs).sum := by rw [hex]; ring
    rw [hdiv, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : ∀ (bs' : List Bracket) (rs' cs' : List (ℕ × ℕ)),
        List.Forall₂ (fun b z =>
          ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * t : ℝ) : ℂ) * I)‖ ≤ eps) bs' rs' →
        List.Forall₂ (fun b z => 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧
          boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧ ‖b30CC z‖ ≤ 1 ∧
          ‖b30CC z - K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 530 / Q30R') bs' cs' →
        |(List.zipWith (fun z c => (b30RC z * b30CC c).re) rs' cs').sum -
          ((bs'.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum| ≤
          (bs'.length : ℝ) * (eps + 530 / Q30R') := by
      intro bs' rs' cs' hr hc
      induction hr generalizing cs' with
      | nil => cases hc; simp
      | @cons b z bs1 rs1 hbz _ ih =>
        cases hc with
        | @cons _ c _ cs1 hbc hcrest =>
          have hih := ih cs1 hcrest
          simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          set γ : ℝ := boxMid (ZetaWindow.simpleBox b)
          have hm1 : ((ZetaWindow.simpleBox b).multiplicity : ℝ) = 1 := by simp [ZetaWindow.simpleBox]
          have hclamp : boxClampedMid H (ZetaWindow.simpleBox b) = γ := by
            unfold boxClampedMid; dsimp only [H, γ]
            rw [min_eq_right (by push_cast; linarith [hbc.2.1]), max_eq_right (by linarith [hbc.1])]
          rw [hm1, one_mul, hclamp]
          have hhead : |(b30RC z * b30CC c).re -
                (Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re| ≤
              eps + 530 / Q30R' := by
            rw [← Complex.sub_re]
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [show b30RC z * b30CC c - Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I) =
              (b30RC z - Complex.exp (((γ * t : ℝ) : ℂ) * I)) * b30CC c +
              Complex.exp (((γ * t : ℝ) : ℂ) * I) * (b30CC c - K ((1 / 2 : ℂ) + (γ : ℂ) * I)) by ring]
            calc ‖_‖ ≤ ‖b30RC z - Complex.exp (((γ * t : ℝ) : ℂ) * I)‖ * ‖b30CC c‖ +
                  ‖Complex.exp (((γ * t : ℝ) : ℂ) * I)‖ * ‖b30CC c - K ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ :=
                    (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
              _ ≤ eps * 1 + 1 * (530 / Q30R') := by
                  rw [Complex.norm_exp_ofReal_mul_I]
                  exact add_le_add (mul_le_mul hbz hbc.2.2.1 (norm_nonneg _) (le_trans (norm_nonneg _) hbz))
                    (mul_le_mul_of_nonneg_left hbc.2.2.2 (by norm_num))
              _ = eps + 530 / Q30R' := by ring
          calc |(b30RC z * b30CC c).re + _ - ((Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re + _)|
              = |((b30RC z * b30CC c).re - (Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re) + _| := by
                congr 1; ring
            _ ≤ |_| + |_| := abs_add_le _ _
            _ ≤ (eps + 530 / Q30R') + (bs1.length : ℝ) * (eps + 530 / Q30R') := add_le_add hhead hih
            _ = ((bs1.length : ℝ) + 1) * (eps + 530 / Q30R') := by ring
    have hbound := hsum bs rots cs hrot hC
    have hlenR : (bs.length : ℝ) ≤ 300 := by exact_mod_cast hlen
    have hmul : (bs.length : ℝ) * (eps + 530 / Q30R') ≤ 300 * (630 / Q30R') := by
      cases hrot with
      | nil => simp; unfold Q30R'; positivity
      | cons h1 _ =>
        have hnn : 0 ≤ eps + 530 / Q30R' := by
          have : 0 ≤ eps := le_trans (norm_nonneg _) h1; unfold Q30R'; positivity
        exact mul_le_mul hlenR (by linarith) hnn (by norm_num)
    have hnum : 2 * (300 * (630 / Q30R')) ≤ 1 / 2000 := by unfold Q30R'; norm_num
    linarith
  constructor
  · have h1 := hgen cMs (fun s => -gvKM_pos σ H s) hM
    have hneg_sum : -gvBoxSumM σ H (Real.exp t) (bs.map ZetaWindow.simpleBox) =
        2 * ((bs.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
            (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I))).re).sum := by
      unfold gvBoxSumM gvBoxTermM; rw [Real.log_exp]
      have hneg_list : ∀ L : List Buthe.ZeroBox,
          -(L.map fun b => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
              gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum =
          (L.map fun b => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
              (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I))).re).sum := by
        intro L; induction L with | nil => simp | cons b rest ih =>
          simp only [List.map_cons, List.sum_cons, mul_neg, Complex.neg_re] at ih ⊢; linarith
      rw [← mul_neg, hneg_list]
    rw [hneg_sum]; exact h1
  · simpa only [gvBoxSumm, gvBoxTermm, Real.log_exp] using hgen cms (gvKm_pos σ H) hm

private lemma scalarGridAux_spec {σ : ℝ} {cMs cms : List (ℕ × ℕ)}
    (hM : List.Forall₂ (PTGVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) active300 cMs)
    (hm : List.Forall₂ (PTGVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) active300 cms) :
    ∀ (l : ℕ) (ss : List (List (ℕ × ℕ))) (d aIdx : ℕ) (rots : List (ℕ × ℕ)) (eps : ℝ)
      (acc : List VerifiedBatch.Pair),
      ss.length = l →
      eps + (l : ℝ) * (8 / Q30R') ≤ 100 / Q30R' →
      (∀ (j : ℕ) (hj : j < ss.length),
        List.Forall₂ (fun b w =>
          ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
            (149 / (256 * (2 : ℝ) ^ (d + j))) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
          active300 (ss.get ⟨j, hj⟩)) →
      List.Forall₂ (fun b z =>
        ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * ptGridMid d aIdx : ℝ) : ℂ) * I)‖ ≤ eps)
        active300 rots →
      ∃ pref : List VerifiedBatch.Pair,
        scalarGridAux cMs cms l ss rots acc = pref ++ acc ∧
        pref.length = 2 ^ l ∧
        ∀ idx : Fin pref.length,
          let vM := (pref.get idx).1
          let vm := (pref.get idx).2
          |((vM.1 : ℝ) - (vM.2 : ℝ)) / (2 : ℝ) ^ 59 -
            (-gvBoxSumM σ ((31500000000 : ℕ) : ℝ) (Real.exp (ptGridMid (d + l) (aIdx * 2 ^ l + idx.1)))
              (active300.map ZetaWindow.simpleBox))| ≤ 1 / 2000 ∧
          |((vm.1 : ℝ) - (vm.2 : ℝ)) / (2 : ℝ) ^ 59 -
            gvBoxSumm σ ((31500000000 : ℕ) : ℝ) (Real.exp (ptGridMid (d + l) (aIdx * 2 ^ l + idx.1)))
              (active300.map ZetaWindow.simpleBox)| ≤ 1 / 2000 := by
  intro l
  induction l with
  | zero =>
    intro ss d aIdx rots eps acc _ heps _ hrot
    refine ⟨[(dotReAux rots cMs 0 0, dotReAux rots cms 0 0)], rfl, rfl, fun idx => ?_⟩
    have hi0 : idx.1 = 0 := Nat.lt_one_iff.mp idx.2
    simp only [hi0, Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero]
    have hlen : active300.length ≤ 300 := List.length_take_le 300 brackets800
    have heps100 : eps ≤ 100 / Q30R' := by simpa using heps
    exact dotRe_gv_approx_pt hlen heps100 hrot hM hm
  | succ l ih =>
    intro ss d aIdx rots eps acc hlen heps hsteps hrot
    cases ss with
    | nil => simp at hlen
    | cons st rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hst := hsteps 0 (by simp)
      simp only [Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at hst
      have hrest : ∀ (j : ℕ) (hj : j < rest.length),
          List.Forall₂ (fun b w =>
            ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
              (149 / (256 * (2 : ℝ) ^ (d + 1 + j))) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
            active300 (rest.get ⟨j, hj⟩) := by
        intro j hj
        have h := hsteps (j + 1) (by simp; omega)
        rw [show d + (j + 1) = d + 1 + j by omega] at h
        simpa using h
      have heps_small : eps ≤ 1 / 100 := by
        have h1 : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * (8 / Q30R') := by unfold Q30R'; positivity
        have h2 : (100 : ℝ) / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
        linarith
      have heps_next : (eps + 8 / Q30R') + (l : ℝ) * (8 / Q30R') ≤ 100 / Q30R' := by
        push_cast at heps; linarith
      have hmidL : ptGridMid (d + 1) (2 * aIdx) = ptGridMid d aIdx - 149 / (256 * (2 : ℝ) ^ d) := by
        unfold ptGridMid; push_cast; rw [pow_succ]; ring
      have hmidR : ptGridMid (d + 1) (2 * aIdx + 1) = ptGridMid d aIdx + 149 / (256 * (2 : ℝ) ^ d) := by
        unfold ptGridMid; push_cast; rw [pow_succ]; ring
      have hMulL : List.Forall₂ (fun b z =>
          ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
            ptGridMid (d + 1) (2 * aIdx) : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R')
          active300 (mulRotorsL rots st) := by
        have hgen : ∀ (bs' rs' ws' : List _),
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * ptGridMid d aIdx : ℝ) : ℂ) * I)‖ ≤ eps) bs' rs' →
            List.Forall₂ (fun b w => ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * (149 / (256 * (2 : ℝ) ^ d)) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R') bs' ws' →
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * ptGridMid (d + 1) (2 * aIdx) : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R')
              bs' (mulRotorsL rs' ws') := by
          intro bs' rs' ws' hr hw
          induction hr generalizing ws' with
          | nil => cases hw; simp [mulRotorsL]
          | @cons b z bs1 rs1 hbz _ ih1 =>
            cases hw with
            | @cons _ w _ ws1 hbw hw1 =>
              simp only [mulRotorsL]
              refine List.Forall₂.cons ?_ (ih1 ws1 hw1)
              rw [hmidL, mul_sub]; exact rotMulL_sound_pt heps_small hbz hbw
        exact hgen active300 rots st hrot hst
      have hMulR : List.Forall₂ (fun b z =>
          ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
            ptGridMid (d + 1) (2 * aIdx + 1) : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R')
          active300 (mulRotorsR rots st) := by
        have hgen : ∀ (bs' rs' ws' : List _),
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * ptGridMid d aIdx : ℝ) : ℂ) * I)‖ ≤ eps) bs' rs' →
            List.Forall₂ (fun b w => ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * (149 / (256 * (2 : ℝ) ^ d)) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R') bs' ws' →
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * ptGridMid (d + 1) (2 * aIdx + 1) : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R')
              bs' (mulRotorsR rs' ws') := by
          intro bs' rs' ws' hr hw
          induction hr generalizing ws' with
          | nil => cases hw; simp [mulRotorsR]
          | @cons b z bs1 rs1 hbz _ ih1 =>
            cases hw with
            | @cons _ w _ ws1 hbw hw1 =>
              simp only [mulRotorsR]
              refine List.Forall₂.cons ?_ (ih1 ws1 hw1)
              rw [hmidR, mul_add]; exact rotMulR_sound_pt heps_small hbz hbw
        exact hgen active300 rots st hrot hst
      obtain ⟨prefR, hEqR, hLenR, hSpecR⟩ := ih rest (d + 1) (2 * aIdx + 1) (mulRotorsR rots st)
        (eps + 8 / Q30R') acc hlen heps_next hrest hMulR
      obtain ⟨prefL, hEqL, hLenL, hSpecL⟩ := ih rest (d + 1) (2 * aIdx) (mulRotorsL rots st)
        (eps + 8 / Q30R') (prefR ++ acc) hlen heps_next hrest hMulL
      refine ⟨prefL ++ prefR, ?_, ?_, fun idx => ?_⟩
      · simp only [scalarGridAux, hEqR, hEqL, List.append_assoc]
      · simp only [List.length_append, hLenL, hLenR, pow_succ]; omega
      · have hd_eq : d + (l + 1) = d + 1 + l := by omega
        by_cases hlt : idx.1 < prefL.length
        · have hget : (prefL ++ prefR).get idx = prefL.get ⟨idx.1, hlt⟩ := by
            simp [List.getElem_append_left hlt]
          rw [hget, hd_eq, show aIdx * 2 ^ (l + 1) + idx.1 = 2 * aIdx * 2 ^ l + idx.1 by rw [pow_succ]; ring]
          exact hSpecL ⟨idx.1, hlt⟩
        · have hge : prefL.length ≤ idx.1 := by omega
          have hsub_lt : idx.1 - prefL.length < prefR.length := by
            have := idx.2; simp only [List.length_append] at this; omega
          have hget : (prefL ++ prefR).get idx = prefR.get ⟨idx.1 - prefL.length, hsub_lt⟩ := by
            simp [List.getElem_append_right hge]
          have hidx_eq : aIdx * 2 ^ (l + 1) + idx.1 = (2 * aIdx + 1) * 2 ^ l + (idx.1 - prefL.length) := by
            rw [hLenL] at hge ⊢
            have h1 : aIdx * 2 ^ (l + 1) + 2 ^ l = (2 * aIdx + 1) * 2 ^ l := by rw [pow_succ]; ring
            omega
          rw [hget, hd_eq, hidx_eq]
          exact hSpecR ⟨idx.1 - prefL.length, hsub_lt⟩

private lemma pairsToBiasedGrid_spec :
    ∀ (ps : List VerifiedBatch.Pair) (gs : List (ℕ × ℕ)),
      pairsToBiasedGrid ps = some gs →
      ∃ hlen : gs.length = ps.length,
        ∀ idx : Fin gs.length,
          |b30RVal (gs.get idx).1 - (((ps.get ⟨idx.1, hlen ▸ idx.2⟩).1.1 : ℝ) - ((ps.get ⟨idx.1, hlen ▸ idx.2⟩).1.2 : ℝ)) / (2 : ℝ) ^ 59| ≤ 1 / Q30R' ∧
          |b30RVal (gs.get idx).2 - (((ps.get ⟨idx.1, hlen ▸ idx.2⟩).2.1 : ℝ) - ((ps.get ⟨idx.1, hlen ▸ idx.2⟩).2.2 : ℝ)) / (2 : ℝ) ^ 59| ≤ 1 / Q30R' := by
  intro ps
  induction ps with
  | nil =>
    intro gs h; simp only [pairsToBiasedGrid, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun idx => Fin.elim0 idx⟩
  | cons p rest ih =>
    rcases p with ⟨vM, vm⟩
    intro gs h
    simp only [pairsToBiasedGrid] at h
    split at h
    · rename_i hfits
      simp only [Bool.and_eq_true] at hfits
      cases hres : pairsToBiasedGrid rest with
      | none => rw [hres] at h; simp at h
      | some gs' =>
        rw [hres] at h; simp only [Option.some.injEq] at h; subst gs
        obtain ⟨hlen, hspec⟩ := ih gs' hres
        refine ⟨by simp [hlen], fun idx => ?_⟩
        rcases idx with ⟨i, hi⟩
        cases i with
        | zero =>
          simp only [List.get_eq_getElem, List.getElem_cons_zero]
          exact ⟨dotToBiasedQ30_approx hfits.1, dotToBiasedQ30_approx hfits.2⟩
        | succ k =>
          have hk : k < gs'.length := by simp at hi; omega
          simp only [List.get_eq_getElem, List.getElem_cons_succ]
          exact hspec ⟨k, hk⟩
    · simp at h

private lemma pt_step_dw_eq (j : ℕ) (hj10 : j < 10) :
    ((Nat.shiftLeft 149 (Nat.sub 88 j) : ℕ) : ℝ) / Q96R =
      149 / (256 * (2 : ℝ) ^ j) := by
  rw [nat_shiftLeft_mul, nat_sub_eq]; unfold Q96R; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hexp : 88 - j + (8 + j) = 96 := by omega
  have hpow : (2 : ℝ) ^ (88 - j) * (256 * (2 : ℝ) ^ j) = (2 : ℝ) ^ 96 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_add, ← pow_add, hexp]
  field_simp [pow_ne_zero 96 (by norm_num : (2 : ℝ) ≠ 0), pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
  push_cast
  rw [← hpow]
  ring

/-- Parametric soundness of `checkPointwiseGVScalar` over ABSTRACT coefficient/step/rotor lists
    (so the kernel NEVER evaluates the closed 1,024-leaf `scalarGridAux` term in WHNF!). -/
private lemma checkPointwiseGVScalar_active300_sound
    {cMs cms : List (ℕ × ℕ)} {ss : List (List (ℕ × ℕ))} {rots : List (ℕ × ℕ)}
    {x : ℝ} (hxLo : ((10 ^ 18 : ℕ) : ℝ) < x) (hxHi : x ≤ ((10 ^ 19 : ℕ) : ℝ))
    (hM : List.Forall₂ (PTGVCoeffApproxM (1 + 1 / Real.log x) ((31500000000 : ℕ) : ℝ)) active300 cMs)
    (hm : List.Forall₂ (PTGVCoeffApproxm (1 + 1 / Real.log x) ((31500000000 : ℕ) : ℝ)) active300 cms)
    (hss_len : ss.length = 10)
    (hsteps : ∀ (j : ℕ) (hj : j < ss.length),
      List.Forall₂ (fun b w =>
        ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
          (149 / (256 * (2 : ℝ) ^ (0 + j))) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
        active300 (ss.get ⟨j, hj⟩))
    (hrot0 : List.Forall₂ (fun b z =>
      ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * ptGridMid 0 0 : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
      active300 rots)
    (hok : checkPointwiseGVScalar PT_H_315E8 cMs cms ss 10 PT_LIN_PAD_Q30 PT_BERN7_PAD_Q30 PT_CAP_Q30 rots = true) :
    let σ := 1 + 1 / Real.log x
    let H : ℝ := (31500000000 : ℕ)
    Real.sqrt x * (31416 / 10000 / H + 5 / H ^ 2) -
        gvBoxSumM σ H x (active300.map ZetaWindow.simpleBox) ≤ 9238 / 10000 ∧
    Real.sqrt x * (31416 / 10000 / H + 5 / H ^ 2) +
        gvBoxSumm σ H x (active300.map ZetaWindow.simpleBox) ≤ 9238 / 10000 := by
  intro σ H
  have hxPos : 0 < x := by norm_num at hxLo; linarith
  have hlogLo : ptGridMid 10 3 ≤ Real.log x :=
    ptGrid_t3_le_log_1e18.trans (Real.log_le_log (by positivity) hxLo.le)
  have hlogHi : Real.log x ≤ ptGridMid 10 1020 :=
    (Real.log_le_log hxPos hxHi).trans log_1e19_le_ptGrid_t1020
  have hlog_gt1 : 1 < Real.log x := by
    have h41 : (41 : ℝ) ≤ ptGridMid 10 3 := by unfold ptGridMid; norm_num
    linarith
  have hσ0 : 0 < σ := by dsimp only [σ]; positivity
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    have : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hlog_gt1.le
    linarith
  have h55 : ∀ b ∈ active300, 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
    have hgen : ∀ {bs cs}, List.Forall₂ (PTGVCoeffApproxM σ H) bs cs →
        ∀ b ∈ bs, 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
      intro bs cs h; induction h with
      | nil => intro _ hb; cases hb
      | @cons b0 _ _ _ h0 _ ih =>
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨h0.1, h0.2.1⟩
        · exact ih b hb'
    exact hgen hM
  unfold checkPointwiseGVScalar at hok
  cases hgrid_eq : pairsToBiasedGrid (scalarGridAux cMs cms 10 ss rots []) with
  | none => rw [hgrid_eq] at hok; simp at hok
  | some grid =>
    rw [hgrid_eq] at hok
    have heps : 5 / Q30R' + (10 : ℝ) * (8 / Q30R') ≤ 100 / Q30R' := by unfold Q30R'; norm_num
    obtain ⟨pref, hPrefEq, hPrefLen, hPrefSpec⟩ := scalarGridAux_spec hM hm 10
      ss 0 0 rots (5 / Q30R') [] hss_len heps hsteps hrot0
    rw [List.append_nil] at hPrefEq
    rw [hPrefEq] at hgrid_eq
    obtain ⟨hGridLen, hGridBias⟩ := pairsToBiasedGrid_spec pref grid hgrid_eq
    have hGridApprox : ∀ idx : Fin grid.length,
        |b30RVal (grid.get idx).1 - (-gvBoxSumM σ H (Real.exp (ptGridMid 10 idx.1))
          (active300.map ZetaWindow.simpleBox))| ≤ 1 / 2000 + 1 / Q30R' ∧
        |b30RVal (grid.get idx).2 - gvBoxSumm σ H (Real.exp (ptGridMid 10 idx.1))
          (active300.map ZetaWindow.simpleBox)| ≤ 1 / 2000 + 1 / Q30R' := by
      intro idx
      have ⟨hb1, hb2⟩ := hGridBias idx
      have ⟨hp1, hp2⟩ := hPrefSpec ⟨idx.1, hGridLen ▸ idx.2⟩
      simp only [Nat.zero_add, Nat.zero_mul] at hp1 hp2
      have ht1 := abs_sub_le (b30RVal (grid.get idx).1)
        ((((pref.get ⟨idx.1, hGridLen ▸ idx.2⟩).1.1 : ℝ) - ((pref.get ⟨idx.1, hGridLen ▸ idx.2⟩).1.2 : ℝ)) / (2 : ℝ) ^ 59)
        (-gvBoxSumM σ H (Real.exp (ptGridMid 10 idx.1)) (active300.map ZetaWindow.simpleBox))
      have ht2 := abs_sub_le (b30RVal (grid.get idx).2)
        ((((pref.get ⟨idx.1, hGridLen ▸ idx.2⟩).2.1 : ℝ) - ((pref.get ⟨idx.1, hGridLen ▸ idx.2⟩).2.2 : ℝ)) / (2 : ℝ) ^ 59)
        (gvBoxSumm σ H (Real.exp (ptGridMid 10 idx.1)) (active300.map ZetaWindow.simpleBox))
      exact ⟨by linarith, by linarith⟩
    have hKbound : ∀ b ∈ active300,
        boxMid (ZetaWindow.simpleBox b) * ‖gvKM_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000 ∧
        boxMid (ZetaWindow.simpleBox b) * ‖gvKm_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000 := by
      intro b hb
      have ⟨hlo, hhi⟩ := h55 b hb
      set γ : ℝ := boxMid (ZetaWindow.simpleBox b)
      set s : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
      have hs_ge : γ ≤ ‖s‖ := by
        have := Complex.abs_im_le_norm s; have him : s.im = γ := by simp [s]
        rw [him, abs_of_pos (by linarith)] at this; exact this
      have hs_ne : s ≠ 0 := norm_pos_iff.mp (by linarith)
      have hs_leH : ‖s‖ ≤ H / 50 := by
        have hreim := Complex.norm_le_abs_re_add_abs_im s
        have hre : s.re = 1 / 2 := by simp [s]
        have him : s.im = γ := by simp [s]
        rw [hre, him, abs_of_pos (by norm_num), abs_of_pos (by linarith)] at hreim
        dsimp only [H]; push_cast; linarith
      have ⟨hKM, hKm⟩ := norm_gvK_pos_sub_inv_le hσ0 hσ2 (by dsimp only [H]; norm_num) hs_ne hs_leH
      have h1s : ‖(1 : ℂ) / s‖ ≤ 1 / γ := by
        rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by linarith) hs_ge
      have hMn : ‖gvKM_pos σ H s‖ ≤ 1 / γ + 55 / H := by linarith [norm_sub_norm_le (gvKM_pos σ H s) (1 / s)]
      have hmn : ‖gvKm_pos σ H s‖ ≤ 1 / γ + 63 / H := by linarith [norm_sub_norm_le (gvKm_pos σ H s) (1 / s)]
      have hγH : γ * (63 / H) ≤ 1 / 6000 := by
        dsimp only [H]; push_cast; rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
      constructor
      · calc γ * ‖gvKM_pos σ H s‖ ≤ γ * (1 / γ + 55 / H) := mul_le_mul_of_nonneg_left hMn (by linarith)
          _ = 1 + γ * (55 / H) := by field_simp [(by linarith : γ ≠ 0)]
          _ ≤ 6001 / 6000 := by
              have : γ * (55 / H) ≤ γ * (63 / H) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) (by dsimp only [H]; positivity)) (by linarith)
              linarith
      · calc γ * ‖gvKm_pos σ H s‖ ≤ γ * (1 / γ + 63 / H) := mul_le_mul_of_nonneg_left hmn (by linarith)
          _ = 1 + γ * (63 / H) := by field_simp [(by linarith : γ ≠ 0)]
          _ ≤ 6001 / 6000 := by linarith
    have hDk : ∀ (m : ℕ) (K : ℂ → ℂ),
        (∀ b ∈ active300, boxMid (ZetaWindow.simpleBox b) *
          ‖K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000) →
        2 * ((active300.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
          |boxClampedMid H b| ^ (m + 1) * ‖K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖).sum ≤
          6001 * (601 : ℝ) ^ m / 10 := by
      intro m K hKb
      have hlist : ∀ (bs : List Bracket),
          (∀ b ∈ bs, 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601) →
          (∀ b ∈ bs, boxMid (ZetaWindow.simpleBox b) *
            ‖K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000) →
          ((bs.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
            |boxClampedMid H b| ^ (m + 1) * ‖K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖).sum ≤
            (bs.length : ℝ) * ((601 : ℝ) ^ m * (6001 / 6000)) := by
        intro bs hbs hKbs
        induction bs with
        | nil => simp
        | cons b rest ih =>
          have hb := hbs b (List.mem_cons_self ..)
          have hK0 := hKbs b (List.mem_cons_self ..)
          have hih := ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
            (fun b' hb' => hKbs b' (List.mem_cons_of_mem _ hb'))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hm1 : ((ZetaWindow.simpleBox b).multiplicity : ℝ) = 1 := by simp [ZetaWindow.simpleBox]
          have hclamp : boxClampedMid H (ZetaWindow.simpleBox b) = boxMid (ZetaWindow.simpleBox b) := by
            unfold boxClampedMid; dsimp only [H]
            rw [min_eq_right (by push_cast; linarith [hb.2]), max_eq_right (by linarith [hb.1])]
          rw [hm1, one_mul, hclamp, abs_of_pos (by linarith [hb.1]), pow_succ, mul_assoc]
          have hpow : boxMid (ZetaWindow.simpleBox b) ^ m ≤ (601 : ℝ) ^ m :=
            pow_le_pow_left₀ (by linarith [hb.1]) hb.2 m
          have hterm : boxMid (ZetaWindow.simpleBox b) ^ m *
                (boxMid (ZetaWindow.simpleBox b) * ‖K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖) ≤
              (601 : ℝ) ^ m * (6001 / 6000) :=
            mul_le_mul hpow hK0 (mul_nonneg (by linarith [hb.1]) (norm_nonneg _)) (by positivity)
          linarith
      have h1 := hlist active300 h55 hKb
      have hlen : (active300.length : ℝ) ≤ 300 := by exact_mod_cast List.length_take_le 300 brackets800
      have h2 : (active300.length : ℝ) * ((601 : ℝ) ^ m * (6001 / 6000)) ≤
          300 * ((601 : ℝ) ^ m * (6001 / 6000)) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      linarith [h1, h2, (show 2 * (300 * ((601 : ℝ) ^ m * (6001 / 6000))) = 6001 * (601 : ℝ) ^ m / 10 by ring)]
    have ⟨hcdM2, hcdm2, hbd2⟩ := gvBoxSum_iteratedDeriv_bound σ H (active300.map ZetaWindow.simpleBox) 2
    have ⟨hcdM8, hcdm8, hbd8⟩ := gvBoxSum_iteratedDeriv_bound σ H (active300.map ZetaWindow.simpleBox) 8
    have hD2_ok : ∀ t ∈ Set.Icc (ptGridMid 10 3) (ptGridMid 10 (2 ^ 10 - 4)),
        |iteratedDeriv 2 (fun u => -gvBoxSumM σ H (Real.exp u) (active300.map ZetaWindow.simpleBox)) t| ≤
          6001 * (601 : ℝ) ^ 1 / 10 ∧
        |iteratedDeriv 2 (fun u => gvBoxSumm σ H (Real.exp u) (active300.map ZetaWindow.simpleBox)) t| ≤
          6001 * (601 : ℝ) ^ 1 / 10 := fun t _ =>
      ⟨(hbd2 t).1.trans (hDk 1 (gvKM_pos σ H) fun b hb => (hKbound b hb).1),
       (hbd2 t).2.trans (hDk 1 (gvKm_pos σ H) fun b hb => (hKbound b hb).2)⟩
    have hD8_ok : ∀ t ∈ Set.Icc (ptGridMid 10 0) (ptGridMid 10 (2 ^ 10 - 1)),
        |iteratedDeriv 8 (fun u => -gvBoxSumM σ H (Real.exp u) (active300.map ZetaWindow.simpleBox)) t| ≤
          6001 * (601 : ℝ) ^ 7 / 10 ∧
        |iteratedDeriv 8 (fun u => gvBoxSumm σ H (Real.exp u) (active300.map ZetaWindow.simpleBox)) t| ≤
          6001 * (601 : ℝ) ^ 7 / 10 := fun t _ =>
      ⟨(hbd8 t).1.trans (hDk 7 (gvKM_pos σ H) fun b hb => (hKbound b hb).1),
       (hbd8 t).2.trans (hDk 7 (gvKm_pos σ H) fun b hb => (hKbound b hb).2)⟩
    have hlinPad_ok : (1 / 2000 + 1 / Q30R') + (6001 * (601 : ℝ) ^ 1 / 10) * (ptGridStep 10) ^ 2 / 8 ≤
        (PT_LIN_PAD_Q30 : ℝ) / Q30R' := by
      unfold PT_LIN_PAD_Q30 ptGridStep Q30R'; norm_num
    have hb7Pad_ok : (8 / 5) * (1 / 2000 + 1 / Q30R') +
        (6001 * (601 : ℝ) ^ 7 / 10) * (ptGridStep 10) ^ 8 * (105 / 16 : ℝ) ^ 2 / 40320 ≤
        (PT_BERN7_PAD_Q30 : ℝ) / Q30R' := by
      unfold PT_BERN7_PAD_Q30 ptGridStep Q30R'; norm_num
    have hcap_le : (PT_CAP_Q30 : ℝ) / Q30R' ≤ 9238 / 10000 := by
      unfold PT_CAP_Q30 Q30R'; norm_num
    have ⟨hU, hD⟩ := checkPointwiseLeaves_sound (H := PT_H_315E8) (d := 10)
      (by unfold PT_H_315E8; decide) (by omega) (by omega)
      (hcdM8.of_le le_top) (hcdm8.of_le le_top) hD2_ok hD8_ok hGridApprox hlinPad_ok hb7Pad_ok hok
      (Real.log x) ⟨hlogLo, hlogHi⟩
    rw [Real.exp_log hxPos] at hU hD
    change Real.sqrt x * (31416 / 10000 / H + 5 / H ^ 2) +
        (-gvBoxSumM σ H x (active300.map ZetaWindow.simpleBox)) ≤ (PT_CAP_Q30 : ℝ) / Q30R' at hU
    change Real.sqrt x * (31416 / 10000 / H + 5 / H ^ 2) +
        gvBoxSumm σ H x (active300.map ZetaWindow.simpleBox) ≤ (PT_CAP_Q30 : ℝ) / Q30R' at hD
    exact ⟨by linarith, by linarith⟩

/-- **Concrete Instantiated Rational-Floor Pointwise-Coupled Theorem on `(10¹⁸, 10¹⁹]`**:
    Directly lifts our pure-`Init` machine-checked `gvPointwise300_1e19_ok` (`1,024` grid points,
    local static floor `localStaticFloorQ`, `998` linear-screened + `19` degree-7 Bernstein refined
    hot cells!) + `gvCoeffs300_ok` to certify for **EVERY real `x ∈ (10¹⁸, 10¹⁹]`**:
    `√x * (31416/10000 / H + 5 / H²) - gvBoxSumM(active300) ≤ 9238 / 10000` and
    `√x * (31416/10000 / H + 5 / H²) + gvBoxSumm(active300) ≤ 9238 / 10000`! -/
theorem gvActive300_1e18_1e19_pointwise_rationalFloor_bound :
    ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let H : ℝ := (31500000000 : ℕ)
      Real.sqrt x * (31416 / 10000 / H + 5 / H ^ 2) -
          gvBoxSumM σ H x (active300.map ZetaWindow.simpleBox) ≤ 9238 / 10000 ∧
      Real.sqrt x * (31416 / 10000 / H + 5 / H ^ 2) +
          gvBoxSumm σ H x (active300.map ZetaWindow.simpleBox) ≤ 9238 / 10000 := by
  intro x hxLo hxHi
  have hlogLo : ptGridMid 10 3 ≤ Real.log x :=
    ptGrid_t3_le_log_1e18.trans (Real.log_le_log (by positivity) hxLo.le)
  have hlog_gt1 : 1 < Real.log x := by
    have h41 : (41 : ℝ) ≤ ptGridMid 10 3 := by unfold ptGridMid; norm_num
    linarith
  have hσ0 : 0 < 1 + 1 / Real.log x := by positivity
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hlog_gt1.le
    linarith
  have ⟨hM, hm⟩ := checkGVCoeffList_sound_pt hσ0 hσ2 active300 cGVM300 cGVm300 gvCoeffs300_ok
  have h601 : ∀ b ∈ active300, boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
    have hgen : ∀ {bs cs}, List.Forall₂ (PTGVCoeffApproxM (1 + 1 / Real.log x) ((31500000000 : ℕ) : ℝ)) bs cs →
        ∀ b ∈ bs, boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
      intro bs cs h; induction h with
      | nil => intro _ hb; cases hb
      | @cons b0 _ _ _ h0 _ ih =>
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact h0.2.1
        · exact ih b hb'
    exact hgen hM
  have hmid_eq : ((Nat.shiftLeft 5453 89 : ℕ) : ℝ) / Q96R = ptGridMid 0 0 := by
    rw [nat_shiftLeft_mul]; unfold ptGridMid Q96R; push_cast; norm_num
  have hrot0 := map_cn48ToB30_approx_pt hmid_eq (by unfold ptGridMid; norm_num) h601
  have hsteps : ∀ (j : ℕ) (hj : j < (buildStepsPT1e19 active300).length),
      List.Forall₂ (fun b w =>
        ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
          (149 / (256 * (2 : ℝ) ^ (0 + j))) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
        active300 ((buildStepsPT1e19 active300).get ⟨j, hj⟩) := by
    intro j hj
    have hj10 : j < 10 := by simpa [buildStepsPT1e19] using hj
    have hget : (buildStepsPT1e19 active300).get ⟨j, hj⟩ = buildStepLevelPT1e19 active300 j := by
      simp [buildStepsPT1e19]
    rw [hget, Nat.zero_add]; unfold buildStepLevelPT1e19
    have hdw_le : 149 / (256 * (2 : ℝ) ^ j) ≤ 45 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity)]; linarith
    exact map_cn48ToB30_approx_pt (pt_step_dw_eq j hj10) hdw_le h601
  exact checkPointwiseGVScalar_active300_sound hxLo hxHi hM hm
    (by simp [buildStepsPT1e19]) hsteps hrot0 gvPointwise300_1e19_ok

/-- **Concrete Instantiated End-to-End Pointwise-Coupled Theorem on `(10¹⁸, 10¹⁹]`**
    (matching the exact `bernPos`/`bernNeg` hypothesis shape of
    `Stage3BandlimitedEndToEnd.psiBoundOn_1e18_1e19_topBands96_scaled_pointwise_OAI_RH`!):
    For EVERY real `x ∈ (10¹⁸, 10¹⁹]` at `H = 3.15 × 10¹⁰`:
    - `√x * (bernPos (2π/H) - 1) - gvBoxSumM (1 + 1/log x) H x active300 ≤ 9238 / 10000`,
    - `√x * (1 - bernNeg (2π/H)) + gvBoxSumm (1 + 1/log x) H x active300 ≤ 9238 / 10000`. -/
theorem gvActive300_1e18_1e19_pointwise_localFloor_bound :
    ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let H : ℝ := (31500000000 : ℕ)
      Real.sqrt x * (bernPos (2 * Real.pi / H) - 1) -
          gvBoxSumM σ H x (active300.map ZetaWindow.simpleBox) ≤ 9238 / 10000 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / H)) +
          gvBoxSumm σ H x (active300.map ZetaWindow.simpleBox) ≤ 9238 / 10000 := by
  intro x hxLo hxHi σ H
  have ⟨hU, hD⟩ := gvActive300_1e18_1e19_pointwise_rationalFloor_bound x hxLo hxHi
  have hHpos : 0 < H := by dsimp only [H]; norm_num
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have ha_pos : 0 < 2 * Real.pi / H := by positivity
  have ha_le1 : 2 * Real.pi / H ≤ 1 := by rw [div_le_one hHpos]; dsimp only [H]; push_cast; linarith
  have hbM : bernPos (2 * Real.pi / H) - 1 ≤ 31416 / 10000 / H + 5 / H ^ 2 := by
    have h1 := bernPos_sub_one_le ha_pos ha_le1
    have h2 : (2 * Real.pi / H) / 2 ≤ 31416 / 10000 / H := by
      rw [show (2 * Real.pi / H) / 2 = Real.pi / H by ring]
      exact div_le_div_of_nonneg_right hpi.le hHpos.le
    have h3 : (2 * Real.pi / H) ^ 2 / 8 ≤ 5 / H ^ 2 := by
      rw [show (2 * Real.pi / H) ^ 2 / 8 = (Real.pi ^ 2 / 2) / H ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg H)
    linarith
  have hbm : 1 - bernNeg (2 * Real.pi / H) ≤ 31416 / 10000 / H + 5 / H ^ 2 := by
    have h1 := one_sub_bernNeg_le ha_pos
    have h2 : (2 * Real.pi / H) / 2 ≤ 31416 / 10000 / H := by
      rw [show (2 * Real.pi / H) / 2 = Real.pi / H by ring]
      exact div_le_div_of_nonneg_right hpi.le hHpos.le
    have h5 : (0 : ℝ) ≤ 5 / H ^ 2 := by positivity
    linarith
  have hMmul := mul_le_mul_of_nonneg_left hbM (Real.sqrt_nonneg x)
  have hmmul := mul_le_mul_of_nonneg_left hbm (Real.sqrt_nonneg x)
  exact ⟨by linarith, by linarith⟩

end
end Buthe.Opt.Stage3GVPointwiseEndToEnd
