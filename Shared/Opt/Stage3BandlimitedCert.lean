import Opt.Stage3BandlimitedMain

/-!
# Machine-Checked `10¹⁹` Static Headroom & Ready-to-Use Certificates for the Graham–Vaaler Zero-Tail Kernel

Builds atop `Opt.Stage3BandlimitedMain` (under OpenAI Family 384 / Full RH) to formally certify
the exact static floor (main-term shift + `gvErrConst / √x`) across `(10¹⁸, 10¹⁹]` at three
production cutoff heights:
1. **`H = 3.15 × 10¹⁰`**: static floor `≤ 32 / 100` (`≥ 0.62` headroom below `0.94` — `4.66×` Hann+Abel!).
2. **`H = 2.20 × 10¹⁰`**: static floor `≤ 46 / 100` (`≥ 0.48` headroom, `1.75×` less Stage-2 work!).
3. **`H = 2.00 × 10¹⁰`**: static floor `≤ 50 / 100` (`≥ 0.44` headroom, `2.02×` less Stage-2 work!).

For each height, exports a ready-to-plug-in `Buthe.PsiBoundOn (10^18) (10^19)` theorem requiring
ONLY an upper bound on the finite oscillatory zero sum (`gvBoxSumM` / `gvBoxSumm`) plus midpoint
discretization error `gvMidErrConst`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3BandlimitedCert

open Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited
open Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3BandlimitedMain

/-! ### 1. Elementary Log / Sqrt / Exp Bounds for `(10¹⁸, 10¹⁹]` -/

private lemma exp_one_lt_272 : Real.exp 1 < 272 / 100 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_one_gt_2718 : (2718 / 1000 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma log_1e19_le_44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ 44 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hpow : ((2718 / 1000 : ℝ) ^ (44 : ℕ)) ≤ Real.exp 44 := by
    calc (2718 / 1000 : ℝ) ^ (44 : ℕ)
        ≤ (Real.exp 1) ^ (44 : ℕ) := pow_le_pow_left₀ (by norm_num) exp_one_gt_2718.le 44
      _ = Real.exp 44 := by rw [← Real.exp_nat_mul]; norm_num
  refine le_trans ?_ hpow
  norm_num

private lemma log_1e18_ge_41 : (41 : ℝ) ≤ Real.log ((10 ^ 18 : ℕ) : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hpow : Real.exp 41 ≤ (272 / 100 : ℝ) ^ (41 : ℕ) := by
    calc Real.exp 41 = (Real.exp 1) ^ (41 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (272 / 100 : ℝ) ^ (41 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_272.le 41
  exact hpow.trans (by norm_num)

private lemma log_H_add_3_le_25 {H : ℝ} (hHpos : 0 < H) (hH : H ≤ 40000000000) :
    Real.log (H + 3) ≤ 25 := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hpow : ((2718 / 1000 : ℝ) ^ (25 : ℕ)) ≤ Real.exp 25 := by
    calc (2718 / 1000 : ℝ) ^ (25 : ℕ)
        ≤ (Real.exp 1) ^ (25 : ℕ) := pow_le_pow_left₀ (by norm_num) exp_one_gt_2718.le 25
      _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
  exact le_trans (by linarith) (le_trans (by norm_num : (40000000003 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (25 : ℕ)) hpow)

private lemma sqrt_1e19_le : Real.sqrt ((10 ^ 19 : ℕ) : ℝ) ≤ 3162277661 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

private lemma sqrt_1e18_eq : Real.sqrt ((10 ^ 18 : ℕ) : ℝ) = 1000000000 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  norm_num

private lemma rpow_sigma_eq_mul_exp {x : ℝ} (hx : 1 < x) :
    x ^ (1 + 1 / Real.log x) = x * Real.exp 1 := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0, mul_one_div_cancel hlog]

/-! ### 2. Uniform Contour Residual Bound on `(10¹⁸, 10¹⁹]` for `H ∈ [2 × 10¹⁰, 4 × 10¹⁰]` -/

/-- For ALL `x ∈ (10¹⁸, 10¹⁹]` and ALL `H ∈ [2 × 10¹⁰, 4 × 10¹⁰]`, the tightened contour error
    `gvErrConst (1 + 1 / log x) H x / √x` is strictly bounded by **`1 / 10000` (`0.0001`)**! -/
theorem gvErrConst_div_sqrt_le_1e_4 {x H : ℝ}
    (hxLo : ((10 ^ 18 : ℕ) : ℝ) < x) (hxHi : x ≤ ((10 ^ 19 : ℕ) : ℝ))
    (hHLo : 20000000000 ≤ H) (hHHi : H ≤ 40000000000) :
    gvErrConst (1 + 1 / Real.log x) H x / Real.sqrt x ≤ 1 / 10000 := by
  have hx1 : 1 < x := by norm_num at hxLo; linarith
  have hx0 : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_lo : (1000000000 : ℝ) ≤ Real.sqrt x := by
    rw [← sqrt_1e18_eq]; exact Real.sqrt_le_sqrt hxLo.le
  have hsq_hi : Real.sqrt x ≤ 3162277661 :=
    (Real.sqrt_le_sqrt hxHi).trans sqrt_1e19_le
  have hlog_lo : (41 : ℝ) ≤ Real.log x :=
    log_1e18_ge_41.trans (Real.log_le_log (by positivity) hxLo.le)
  have hlog_hi : Real.log x ≤ 44 :=
    (Real.log_le_log hx0 hxHi).trans log_1e19_le_44
  have hlog_pos : 0 < Real.log x := by linarith
  have hlogH : Real.log (H + 3) ≤ 25 := log_H_add_3_le_25 (by linarith) hHHi
  have hlogH_nn : 0 ≤ Real.log (H + 3) := Real.log_nonneg (by linarith)
  have hHpos : 0 < H := by linarith
  have hxσ : x ^ (1 + 1 / Real.log x) / Real.sqrt x = Real.exp 1 * Real.sqrt x := by
    rw [rpow_sigma_eq_mul_exp hx1]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    field_simp [hsq_pos.ne']
    linarith [hsq]
  have hxσ_le : x ^ (1 + 1 / Real.log x) / Real.sqrt x ≤ 8610000000 := by
    rw [hxσ]
    have h1 := mul_le_mul exp_one_lt_272.le hsq_hi hsq_pos.le (by norm_num)
    linarith
  have hσ_sub : 1 / ((1 + 1 / Real.log x) - 1) = Real.log x := by
    have : (1 + 1 / Real.log x) - 1 = 1 / Real.log x := by ring
    rw [this, one_div_one_div]
  have hinvLog : 1 / Real.log x ≤ 1 / 41 :=
    one_div_le_one_div_of_le (by norm_num) hlog_lo
  have hH2_lo : (400000000000000000000 : ℝ) ≤ H ^ 2 := by nlinarith
  -- Bound each of the 4 additive pieces of `gvErrConst / √x`
  have hp1 : 2 / Real.sqrt x ≤ 1 / 100000000 := by
    rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith
  have hp2 : (x ^ (1 + 1 / Real.log x) / H ^ 2) *
      (700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
        37000000 / Real.log x +
        35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x) / Real.sqrt x ≤ 7 / 100000 := by
    have hbr : 700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
        37000000 / Real.log x +
        35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x ≤ 3100000 := by
      rw [hσ_sub]
      have hsq50 : (Real.log (H + 3) + 25) ^ 2 ≤ 2500 := by nlinarith
      have h1 : 37000000 / Real.log x ≤ 37000000 / 41 := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinvLog (by norm_num : (0 : ℝ) ≤ 37000000)
      have h2 : 35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x ≤ 35000 * 2500 / 41 := by
        calc 35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x
            ≤ 35000 * 2500 / Real.log x :=
              div_le_div_of_nonneg_right (by linarith) hlog_pos.le
          _ ≤ 35000 * 2500 / 41 := by
              simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinvLog (by norm_num : (0 : ℝ) ≤ 35000 * 2500)
      linarith
    have hbr_nn : 0 ≤ 700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
        37000000 / Real.log x +
        35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x := by
      rw [hσ_sub]; positivity
    have hrew : (x ^ (1 + 1 / Real.log x) / H ^ 2) *
        (700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
          37000000 / Real.log x +
          35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x) / Real.sqrt x =
        (x ^ (1 + 1 / Real.log x) / Real.sqrt x) *
          (700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
            37000000 / Real.log x +
            35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x) / H ^ 2 := by ring
    rw [hrew, div_le_iff₀ (sq_pos_of_pos hHpos)]
    have hnum : (x ^ (1 + 1 / Real.log x) / Real.sqrt x) *
        (700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
          37000000 / Real.log x +
          35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x) ≤ 8610000000 * 3100000 :=
      mul_le_mul hxσ_le hbr hbr_nn (by norm_num)
    nlinarith
  have hp3 : (2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ)) / Real.sqrt x ≤ 1 / 100000000 := by
    have hx2 : x ^ (3 / 2 : ℝ) * Real.sqrt x = x ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      norm_num
    rw [div_div, hx2, div_le_div_iff₀ (sq_pos_of_pos hx0) (by norm_num)]
    have hlog3H : Real.log (3 + H) ≤ 25 := by rw [add_comm]; exact hlogH
    have hx_ge : (10 ^ 18 : ℝ) ≤ x := by exact_mod_cast hxLo.le
    have hnum : 2 * H * (14 + Real.log (3 + H)) ≤ 2 * 40000000000 * (14 + 25) := by nlinarith
    nlinarith [sq_nonneg x]
  have hp4 : ((Real.sqrt x / H ^ 2) * (100000 + 320 * (6 * Real.log (H + 3) + 120))) / Real.sqrt x ≤
      1 / 100000000 := by
    have hrew : ((Real.sqrt x / H ^ 2) * (100000 + 320 * (6 * Real.log (H + 3) + 120))) / Real.sqrt x =
        (100000 + 320 * (6 * Real.log (H + 3) + 120)) / H ^ 2 := by
      field_simp [hsq_pos.ne']
    rw [hrew, div_le_div_iff₀ (sq_pos_of_pos hHpos) (by norm_num)]
    nlinarith
  unfold gvErrConst
  have hsplit : (2 +
      (x ^ (1 + 1 / Real.log x) / H ^ 2) *
        (700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
          37000000 / Real.log x +
          35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x) +
      2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ) +
      (Real.sqrt x / H ^ 2) * (100000 + 320 * (6 * Real.log (H + 3) + 120))) / Real.sqrt x =
    2 / Real.sqrt x +
    (x ^ (1 + 1 / Real.log x) / H ^ 2) *
        (700 * (1 / ((1 + 1 / Real.log x) - 1) + 8) +
          37000000 / Real.log x +
          35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x) / Real.sqrt x +
    (2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ)) / Real.sqrt x +
    ((Real.sqrt x / H ^ 2) * (100000 + 320 * (6 * Real.log (H + 3) + 120))) / Real.sqrt x := by
    ring
  rw [hsplit]
  linarith

/-! ### 3. Main-Term Shift Bound & Ready-to-Use `10¹⁹` Master Theorems (`H = 3.15e10, 2.2e10, 2.0e10`) -/

private lemma gv_main_shift_le {x H : ℝ} (_hx0 : 0 < x) (hxHi : x ≤ ((10 ^ 19 : ℕ) : ℝ))
    (hHLo : 20000000000 ≤ H) :
    Real.sqrt x * (bernPos (2 * Real.pi / H) - 1) ≤ 3162277661 * (31416 / 10000 / H + 5 / H ^ 2) ∧
    Real.sqrt x * (1 - bernNeg (2 * Real.pi / H)) ≤ 3162277661 * (31416 / 10000 / H) := by
  have hHpos : 0 < H := by linarith
  have ha_pos : 0 < 2 * Real.pi / H := by positivity
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have ha_le1 : 2 * Real.pi / H ≤ 1 := by
    rw [div_le_one hHpos]; linarith
  have hsq : Real.sqrt x ≤ 3162277661 := (Real.sqrt_le_sqrt hxHi).trans sqrt_1e19_le
  have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  constructor
  · have h1 := bernPos_sub_one_le ha_pos ha_le1
    have h2 : (2 * Real.pi / H) / 2 + (2 * Real.pi / H) ^ 2 / 8 ≤ 31416 / 10000 / H + 5 / H ^ 2 := by
      have ha_half : (2 * Real.pi / H) / 2 ≤ 31416 / 10000 / H := by
        rw [show (2 * Real.pi / H) / 2 = Real.pi / H by ring]
        exact div_le_div_of_nonneg_right hpi.le hHpos.le
      have ha_sq : (2 * Real.pi / H) ^ 2 / 8 ≤ 5 / H ^ 2 := by
        have : (2 * Real.pi / H) ^ 2 / 8 = (Real.pi ^ 2 / 2) / H ^ 2 := by ring
        rw [this]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg H)
        nlinarith [Real.pi_pos]
      linarith
    have hnn : 0 ≤ bernPos (2 * Real.pi / H) - 1 := by linarith [one_lt_bernPos ha_pos]
    exact mul_le_mul hsq (h1.trans h2) hnn (by norm_num)
  · have h1 := one_sub_bernNeg_le ha_pos
    have h2 : (2 * Real.pi / H) / 2 ≤ 31416 / 10000 / H := by
      rw [show (2 * Real.pi / H) / 2 = Real.pi / H by ring]
      exact div_le_div_of_nonneg_right hpi.le hHpos.le
    have hnn : 0 ≤ 1 - bernNeg (2 * Real.pi / H) := by linarith [bernNeg_lt_one ha_pos]
    exact mul_le_mul hsq (h1.trans h2) hnn (by norm_num)

/-- **Machine-Verified `10¹⁹` Static Floor at `H = 3.15 × 10¹⁰`**:
    Total static floor `≤ 32 / 100` (`0.32`), leaving **`≥ 62 / 100` (`0.62`) headroom** below `0.94`! -/
theorem gv_static_floor_1e19_H315e8 {x : ℝ}
    (hxLo : ((10 ^ 18 : ℕ) : ℝ) < x) (hxHi : x ≤ ((10 ^ 19 : ℕ) : ℝ)) :
    let H : ℝ := (31500000000 : ℕ)
    let σ := 1 + 1 / Real.log x
    Real.sqrt x * (bernPos (2 * Real.pi / H) - 1) + gvErrConst σ H x / Real.sqrt x ≤ 32 / 100 ∧
    Real.sqrt x * (1 - bernNeg (2 * Real.pi / H)) + gvErrConst σ H x / Real.sqrt x ≤ 32 / 100 := by
  have hx0 : 0 < x := by norm_num at hxLo; linarith
  have hErr := gvErrConst_div_sqrt_le_1e_4 hxLo hxHi
    (H := ((31500000000 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  have ⟨hM, hm⟩ := gv_main_shift_le hx0 hxHi (H := ((31500000000 : ℕ) : ℝ)) (by norm_num)
  constructor <;> (norm_num at hErr hM hm ⊢; linarith)

/-- **Machine-Verified `10¹⁹` Static Floor at `H = 2.20 × 10¹⁰`** (`1.75×` less Stage-2 work!):
    Total static floor `≤ 46 / 100` (`0.46`), leaving **`≥ 48 / 100` (`0.48`) headroom** below `0.94`! -/
theorem gv_static_floor_1e19_H22e9 {x : ℝ}
    (hxLo : ((10 ^ 18 : ℕ) : ℝ) < x) (hxHi : x ≤ ((10 ^ 19 : ℕ) : ℝ)) :
    let H : ℝ := (22000000000 : ℕ)
    let σ := 1 + 1 / Real.log x
    Real.sqrt x * (bernPos (2 * Real.pi / H) - 1) + gvErrConst σ H x / Real.sqrt x ≤ 46 / 100 ∧
    Real.sqrt x * (1 - bernNeg (2 * Real.pi / H)) + gvErrConst σ H x / Real.sqrt x ≤ 46 / 100 := by
  have hx0 : 0 < x := by norm_num at hxLo; linarith
  have hErr := gvErrConst_div_sqrt_le_1e_4 hxLo hxHi
    (H := ((22000000000 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  have ⟨hM, hm⟩ := gv_main_shift_le hx0 hxHi (H := ((22000000000 : ℕ) : ℝ)) (by norm_num)
  constructor <;> (norm_num at hErr hM hm ⊢; linarith)

/-- **Machine-Verified `10¹⁹` Static Floor at `H = 2.00 × 10¹⁰`** (`2.02×` less Stage-2 work!):
    Total static floor `≤ 50 / 100` (`0.50`), leaving **`≥ 44 / 100` (`0.44`) headroom** below `0.94`! -/
theorem gv_static_floor_1e19_H20e9 {x : ℝ}
    (hxLo : ((10 ^ 18 : ℕ) : ℝ) < x) (hxHi : x ≤ ((10 ^ 19 : ℕ) : ℝ)) :
    let H : ℝ := (20000000000 : ℕ)
    let σ := 1 + 1 / Real.log x
    Real.sqrt x * (bernPos (2 * Real.pi / H) - 1) + gvErrConst σ H x / Real.sqrt x ≤ 50 / 100 ∧
    Real.sqrt x * (1 - bernNeg (2 * Real.pi / H)) + gvErrConst σ H x / Real.sqrt x ≤ 50 / 100 := by
  have hx0 : 0 < x := by norm_num at hxLo; linarith
  have hErr := gvErrConst_div_sqrt_le_1e_4 hxLo hxHi
    (H := ((20000000000 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  have ⟨hM, hm⟩ := gv_main_shift_le hx0 hxHi (H := ((20000000000 : ℕ) : ℝ)) (by norm_num)
  constructor <;> (norm_num at hErr hM hm ⊢; linarith)

/-- **DEPRECATED (Unsatisfiable Uniform Cap on `(10¹⁸, 10¹⁹]` — DO NOT USE for Full Table)**:
    Uniform `≤ 62 / 100` across `(10¹⁸, 10¹⁹]` is unsatisfiable near `x ≈ 1.325e18` (`osc > 0.7282`).
    Use `Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_OAI_RH` instead! -/
@[deprecated "Use Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_OAI_RH instead" (since := "2026-12-15")]
theorem psiBoundOn_1e18_1e19_of_gvSum_H315e8
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 31500000000 boxes)
    (hOsc : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConst boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      -gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x boxes + midErr ≤ 62 / 100 ∧
       gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x boxes + midErr ≤ 62 / 100) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_OAI_RH (by norm_num) hval (by norm_num) ?_
  intro x hlo hhi
  have ⟨hF1, hF2⟩ := gv_static_floor_1e19_H315e8 hlo hhi
  have ⟨hO1, hO2⟩ := hOsc x hlo hhi
  constructor <;> linarith

/-- **DEPRECATED (Unsatisfiable Uniform Cap on `(10¹⁸, 10¹⁹]`)**:
    Use `Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_OAI_RH` instead! -/
@[deprecated "Use Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_OAI_RH instead" (since := "2026-12-15")]
theorem psiBoundOn_1e18_1e19_of_gvSum_H22e9
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 22000000000 boxes)
    (hOsc : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConst boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      -gvBoxSumM σ ((22000000000 : ℕ) : ℝ) x boxes + midErr ≤ 48 / 100 ∧
       gvBoxSumm σ ((22000000000 : ℕ) : ℝ) x boxes + midErr ≤ 48 / 100) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_OAI_RH (by norm_num) hval (by norm_num) ?_
  intro x hlo hhi
  have ⟨hF1, hF2⟩ := gv_static_floor_1e19_H22e9 hlo hhi
  have ⟨hO1, hO2⟩ := hOsc x hlo hhi
  constructor <;> linarith

/-- **DEPRECATED (Unsatisfiable Uniform Cap on `(10¹⁸, 10¹⁹]`)**:
    Use `Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_OAI_RH` instead! -/
@[deprecated "Use Stage3BandlimitedWeighted.psiBoundOn_1e18_1e19_pointwise_OAI_RH instead" (since := "2026-12-15")]
theorem psiBoundOn_1e18_1e19_of_gvSum_H20e9
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 20000000000 boxes)
    (hOsc : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConst boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      -gvBoxSumM σ ((20000000000 : ℕ) : ℝ) x boxes + midErr ≤ 44 / 100 ∧
       gvBoxSumm σ ((20000000000 : ℕ) : ℝ) x boxes + midErr ≤ 44 / 100) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_OAI_RH (by norm_num) hval (by norm_num) ?_
  intro x hlo hhi
  have ⟨hF1, hF2⟩ := gv_static_floor_1e19_H20e9 hlo hhi
  have ⟨hO1, hO2⟩ := hOsc x hlo hhi
  constructor <;> linarith

end Buthe.Opt.Stage3BandlimitedCert
