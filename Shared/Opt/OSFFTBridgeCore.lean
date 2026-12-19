import Opt.OSFFTBridgeBase
import Buthe.StageTwo.ZetaWindow
import Buthe.StageTwo.Multiplicity

/-! # Unconditional Soundness Bridge for the Pure-`Init` Pure-`Nat` 1-Mul Kronecker OS-FFT Kernel

Proves that `checkOSWindow cert = true` (from `Opt/OSFFTKernel.lean`, pure `Init` with `[propext]` only)
unconditionally implies:
1. Alternating strict signs of `Zeta.hardyZ` at every certified grid sample `gridPoint cert m`, hence
   a verified critical-line zero `riemannZeta (1/2 + I * t) = 0` inside EVERY adjacent sample pair.
2. Combined with Turing prefix count bounds (`ZetaWindow.count lo hi ≤ cert.sampleIdxs.length - 1`),
   full `Buthe.CriticalLineOn lo hi` (and simplicity of every zero in `(lo, hi]`), plus seamless
   adjacent-window gluing `criticalLineOn_append`.

ZERO `sorry`, ZERO `native_decide`, pure standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Buthe.StageTwo.Opt.OSBridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel

set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-! ### 1. Grid Geometry, `OSWindowCert.Valid`, `expI`, and Core Analytic Bounds -/

theorem abs_nat_div_sub_le (a d : Nat) (hd : 0 < d) :
    |((a / d : Nat) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have ⟨h1, h2⟩ := nat_div_real_bounds a d hd
  rw [abs_le]; constructor <;> linarith only [h1, h2]

noncomputable def gridPoint (cert : OSWindowCert) (m : Nat) : ℝ :=
  ((cert.t0Num + m * cert.hNum : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)

noncomputable def tCenter (cert : OSWindowCert) : ℝ :=
  gridPoint cert cert.cIdx

noncomputable def hR (cert : OSWindowCert) : ℝ :=
  (cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)

noncomputable def duR (cert : OSWindowCert) : ℝ :=
  (cert.duNum : ℝ) / ((2 ^ cert.duShift : Nat) : ℝ)

def _root_.Buthe.StageTwo.Opt.OSKernel.F80.Encloses (f : F80) (x : ℝ) : Prop :=
  |x - (f.c : ℝ) / ((2 ^ 80 : Nat) : ℝ)| ≤ (f.r : ℝ) / ((2 ^ 80 : Nat) : ℝ)

structure _root_.Buthe.StageTwo.Opt.OSKernel.ThetaAnchor80.Valid (a : ThetaAnchor80) : Prop where
  hAnchor : ∃ u0Val : ℝ, 0 < u0Val ∧ a.u0.Encloses u0Val ∧ a.logU0.Encloses (Real.log u0Val)
  hLogRad : a.logU0.r < 2 ^ 80

/-- Minimal validity predicate for an `OSWindowCert`: ONLY the mathematical anchor `(u0, logU0)`
    (every numerical guard, Taylor radius, RS bound, and error budget is checked inside `checkOSWindow`). -/
def _root_.Buthe.StageTwo.Opt.OSKernel.OSWindowCert.Valid (cert : OSWindowCert) : Prop :=
  cert.anchor.Valid

theorem gridPoint_eq_tCenter_add (cert : OSWindowCert) (m : Nat) :
    gridPoint cert m = tCenter cert + (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * hR cert := by
  unfold tCenter gridPoint hR
  push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cert.tShift := by positivity
  field_simp [hpos.ne']
  ring

theorem gridPoint_mono (cert : OSWindowCert) {a b : Nat} (hab : a ≤ b) :
    gridPoint cert a ≤ gridPoint cert b := by
  unfold gridPoint
  have hpos : (0 : ℝ) < ((2 ^ cert.tShift : Nat) : ℝ) := by positivity
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right cert.hNum hab) cert.t0Num

theorem gridPoint_exact_shift (n sh : Nat) (hsh : sh ≤ 80) :
    ((Nat.shiftLeft n (Nat.sub 96 sh) : Nat) : ℝ) / Q96R = (n : ℝ) / ((2 ^ sh : Nat) : ℝ) := by
  rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold Q96R
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have h96 : (2 : ℝ) ^ 96 = (2 : ℝ) ^ sh * (2 : ℝ) ^ (96 - sh) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [h96]
  have h1 : (2 : ℝ) ^ sh ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (96 - sh) ≠ 0 := by positivity
  field_simp [h1, h2]

theorem halfDu_exact_shift (duNum duShift : Nat) (hsh : duShift ≤ 80) :
    ((Nat.shiftRight (Nat.shiftLeft duNum (Nat.sub 96 duShift)) 1 : Nat) : ℝ) / Q96R =
      ((duNum : ℝ) / ((2 ^ duShift : Nat) : ℝ)) / 2 := by
  have h96 : Nat.sub 96 duShift = (95 - duShift) + 1 := by rw [nat_sub_eq]; omega
  have heq : Nat.shiftRight (Nat.shiftLeft duNum (Nat.sub 96 duShift)) 1 =
      duNum * 2 ^ (95 - duShift) := by
    rw [nat_shiftRight_div, nat_shiftLeft_mul, h96, pow_succ, ← mul_assoc, pow_one,
      Nat.mul_div_cancel _ (by norm_num)]
  rw [heq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold Q96R
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ 96 = (2 : ℝ) ^ duShift * (2 : ℝ) ^ (95 - duShift) * 2 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [hpow]
  have h1 : (2 : ℝ) ^ duShift ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (95 - duShift) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Complex unit phase `e^{i θ}` for `θ : ℝ`. -/
noncomputable def expI (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

theorem expI_re (θ : ℝ) : (expI θ).re = Real.cos θ := by
  unfold expI; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re θ

theorem expI_im (θ : ℝ) : (expI θ).im = Real.sin θ := by
  unfold expI; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im θ

theorem norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := by
  unfold expI; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

theorem expI_zero : expI 0 = 1 := by simp [expI]

theorem expI_add (a b : ℝ) : expI (a + b) = expI a * expI b := by
  unfold expI; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem expI_sub (a b : ℝ) : expI (a - b) = expI a * expI (-b) := by
  rw [← expI_add, sub_eq_add_neg]

theorem norm_expI_sub_expI_le (a b : ℝ) : ‖expI a - expI b‖ ≤ |a - b| := by
  have hsp : expI a - expI b = expI b * (expI (a - b) - 1) := by
    rw [mul_sub, mul_one, ← expI_add, add_sub_cancel]
  rw [hsp, norm_mul, norm_expI, one_mul]
  unfold expI
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

theorem complex_norm_le_of_re_im {z : ℂ} {a b : ℝ} (ha : |z.re| ≤ a) (hb : |z.im| ≤ b) :
    ‖z‖ ≤ a + b := by
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  linarith

theorem complex_norm_le_sqrt2_of_coords {z : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hr : |z.re| ≤ ε) (hi : |z.im| ≤ ε) : ‖z‖ ≤ 1.42 * ε := by
  have hsq : ‖z‖ ^ 2 ≤ (1.42 * ε) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : z.re * z.re ≤ ε ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have him : z.im * z.im ≤ ε ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have h2 : (2 : ℝ) * ε ^ 2 ≤ (1.42 * ε) ^ 2 := by
      have : (1.42 * ε) ^ 2 - 2 * ε ^ 2 = 0.0164 * ε ^ 2 := by ring
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.0164) (sq_nonneg ε)]
    linarith
  nlinarith only [hsq, norm_nonneg z, hε]

theorem norm_cn48Val_sub_expI_of_coords {z : CN48} {θ ε : ℝ} (hε : 0 ≤ ε)
    (hr : |n48Val z.re - Real.cos θ| ≤ ε) (hi : |n48Val z.im - Real.sin θ| ≤ ε) :
    ‖cn48Val z - expI θ‖ ≤ 1.42 * ε := by
  apply complex_norm_le_sqrt2_of_coords hε
  · simpa [expI_re] using hr
  · simpa [expI_im] using hi

theorem norm_CN48_mul_sub_le {a b : CN48}
    (ha : |n48Val a.re| ≤ 20 ∧ |n48Val a.im| ≤ 20)
    (hb : |n48Val b.re| ≤ 20 ∧ |n48Val b.im| ≤ 20) :
    ‖cn48Val (a.mul b) - cn48Val a * cn48Val b‖ ≤ 4 / Q48R := by
  have ⟨hr, hi⟩ := CN48_mul_approx ha hb
  have hsq : ‖cn48Val (a.mul b) - cn48Val a * cn48Val b‖ ^ 2 ≤ (4 / Q48R) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, cn48Val_re, cn48Val_im]
    have h1 : (n48Val (a.mul b).re - (cn48Val a * cn48Val b).re) ^ 2 ≤ (2 / Q48R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have h2 : (n48Val (a.mul b).im - (cn48Val a * cn48Val b).im) ^ 2 ≤ (3 / Q48R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have h3 : (2 / Q48R) ^ 2 + (3 / Q48R) ^ 2 ≤ (4 / Q48R) ^ 2 := by
      have : (4 / Q48R) ^ 2 - ((2 / Q48R) ^ 2 + (3 / Q48R) ^ 2) = 3 / Q48R ^ 2 := by ring
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg Q48R)]
    rw [← sq, ← sq]; linarith
  have hpos : (0 : ℝ) ≤ 4 / Q48R := by positivity
  nlinarith only [hsq, norm_nonneg (cn48Val (a.mul b) - cn48Val a * cn48Val b), hpos]

theorem norm_CN48_mul_sub_le_wide {a b : CN48}
    (ha : |n48Val a.re| ≤ 600 ∧ |n48Val a.im| ≤ 600)
    (hb : |n48Val b.re| ≤ 1.05 ∧ |n48Val b.im| ≤ 1.05 ∧ |n48Val b.re + n48Val b.im| ≤ 1.5) :
    ‖cn48Val (a.mul b) - cn48Val a * cn48Val b‖ ≤ 4 / Q48R := by
  have ⟨hr, hi⟩ := CN48_mul_approx_wide ha hb
  have hsq : ‖cn48Val (a.mul b) - cn48Val a * cn48Val b‖ ^ 2 ≤ (4 / Q48R) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, cn48Val_re, cn48Val_im]
    have h1 : (n48Val (a.mul b).re - (cn48Val a * cn48Val b).re) ^ 2 ≤ (2 / Q48R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have h2 : (n48Val (a.mul b).im - (cn48Val a * cn48Val b).im) ^ 2 ≤ (3 / Q48R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have h3 : (2 / Q48R) ^ 2 + (3 / Q48R) ^ 2 ≤ (4 / Q48R) ^ 2 := by
      have : (4 / Q48R) ^ 2 - ((2 / Q48R) ^ 2 + (3 / Q48R) ^ 2) = 3 / Q48R ^ 2 := by ring
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg Q48R)]
    rw [← sq, ← sq]; linarith
  have hpos : (0 : ℝ) ≤ 4 / Q48R := by positivity
  nlinarith only [hsq, norm_nonneg (cn48Val (a.mul b) - cn48Val a * cn48Val b), hpos]

/-- Exact constant-1 imaginary exponential Taylor remainder:
    `‖e^{-i y} - ∑_{r < R} (-i y)^r / r!‖ ≤ |y|^R / R!` for ALL `y : ℝ` and ALL `R : ℕ`! -/
theorem exp_neg_I_taylor_bound (R : Nat) (y : ℝ) :
    ‖Complex.exp (-Complex.I * (y : ℂ)) -
      ∑ r ∈ range R, (-Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
      |y| ^ R / (Nat.factorial R : ℝ) := by
  let E : Nat → ℝ → ℂ := fun k t =>
    Complex.exp (-Complex.I * (t : ℂ)) -
      ∑ r ∈ range k, (-Complex.I * (t : ℂ)) ^ r / (Nat.factorial r : ℂ)
  suffices h : ∀ k (t : ℝ), ‖E k t‖ ≤ |t| ^ k / (Nat.factorial k : ℝ) from h R y
  intro k
  induction k with
  | zero =>
    intro t
    simp only [E, range_zero, sum_empty, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  | succ k ih =>
    intro t
    have hE0 : E (k + 1) 0 = 0 := by
      simp only [E, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_range_succ']
      simp
    have hderiv : ∀ x : ℝ, HasDerivAt (E (k + 1)) (-Complex.I * E k x) x := by
      intro x
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)))
          (-Complex.I * Complex.exp (-Complex.I * (x : ℂ))) x := by
        have h1 : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ)) (-Complex.I) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I)
        simpa [mul_comm] using h1.cexp
      have hterm : ∀ r ∈ range (k + 1),
          HasDerivAt (fun s : ℝ => (-Complex.I * (s : ℂ)) ^ r / (Nat.factorial r : ℂ))
            (if r = 0 then 0 else (-Complex.I) * ((-Complex.I * (x : ℂ)) ^ (r - 1) / (Nat.factorial (r - 1) : ℂ))) x := by
        intro r _
        cases r with
        | zero => simp [hasDerivAt_const]
        | succ m =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ)) (-Complex.I) x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I)
          have hpow := hlin.pow (m + 1)
          have hdiv := hpow.div_const (Nat.factorial (m + 1) : ℂ)
          convert hdiv using 1
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          rw [Nat.add_sub_cancel]; field_simp [hm1]
      have hsum := HasDerivAt.fun_sum hterm
      have hsumEq : (∑ r ∈ range (k + 1),
          if r = 0 then (0 : ℂ) else (-Complex.I) * ((-Complex.I * (x : ℂ)) ^ (r - 1) / (Nat.factorial (r - 1) : ℂ))) =
          -Complex.I * ∑ r ∈ range k, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
        rw [Finset.sum_range_succ', if_pos rfl, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp
      rw [hsumEq] at hsum
      convert hexp.sub hsum using 1
      simp only [E]; ring
    have hcont : Continuous (fun x : ℝ => -Complex.I * E k x) := by
      unfold E; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable 0 t)
    rw [hE0, sub_zero] at hftc
    rw [← hftc]
    have hnorm : ∀ x ∈ Set.uIoc (0 : ℝ) t, ‖-Complex.I * E k x‖ ≤ |x| ^ k / (Nat.factorial k : ℝ) := by
      intro x _
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact ih x
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := |t| ^ k / (Nat.factorial k : ℝ))
      fun x hx => by
        refine (hnorm x hx).trans ?_
        have hxle : |x| ≤ |t| := by
          rcases le_total 0 t with ht | ht
          · rw [Set.uIoc_of_le ht] at hx
            rw [abs_of_pos hx.1, abs_of_nonneg ht]; exact hx.2
          · rw [Set.uIoc_of_ge ht] at hx
            rw [abs_of_nonpos hx.2, abs_of_nonpos ht]; linarith [hx.1]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxle k) (by positivity)
    -- Use the sharper integral `∫_0^{|t|} u^k / k! du = |t|^{k+1} / (k+1)!`
    have hint : ∀ (a : ℝ), 0 ≤ a →
        ‖∫ x in (0 : ℝ)..a, -Complex.I * E k x‖ ≤ a ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      intro a ha
      have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := 0) (b := a) ha
        (f := fun x : ℝ => -Complex.I * E k x) (g := fun x : ℝ => x ^ k / (Nat.factorial k : ℝ))
        (Filter.Eventually.of_forall fun x hx => by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
          simpa [abs_of_pos hx.1] using ih x)
        (((continuous_pow k).div_const _).intervalIntegrable 0 a)
      have hval : ∫ x in (0 : ℝ)..a, x ^ k / (Nat.factorial k : ℝ) = a ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
          div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
      exact hbd.trans_eq hval
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; exact hint t ht
    · have hneg : ∫ x in (0 : ℝ)..t, -Complex.I * E k x = -(∫ x in t..(0 : ℝ), -Complex.I * E k x) :=
        intervalIntegral.integral_symm t 0
      rw [hneg, norm_neg, abs_of_nonpos ht]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := t) (b := 0) ht
        (f := fun x : ℝ => -Complex.I * E k x) (g := fun x : ℝ => (-x) ^ k / (Nat.factorial k : ℝ))
        (Filter.Eventually.of_forall fun x hx => by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
          simpa [abs_of_nonpos hx.2] using ih x)
        ((((continuous_neg).pow k).div_const _).intervalIntegrable t 0)
      have hval : ∫ x in t..(0 : ℝ), (-x) ^ k / (Nat.factorial k : ℝ) = (-t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        have hsub : ∫ x in t..(0 : ℝ), (-x) ^ k / (Nat.factorial k : ℝ) =
            ∫ x in (0 : ℝ)..(-t), x ^ k / (Nat.factorial k : ℝ) := by
          simpa using intervalIntegral.integral_comp_neg (f := fun x : ℝ => x ^ k / (Nat.factorial k : ℝ)) (a := t) (b := 0)
        rw [hsub, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
          div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
      exact hbd.trans_eq hval

theorem sum_inv_sqrt_le (ν : Nat) :
    ∑ n ∈ Finset.Icc 1 ν, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt ν := by
  induction ν with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hpos : 0 < Real.sqrt ((n + 1 : Nat) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : Nat) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hstep : 1 / Real.sqrt ((n + 1 : Nat) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : Nat) : ℝ) - Real.sqrt (n : ℝ)) := by
      rw [div_le_iff₀ hpos]
      have hsq1 : Real.sqrt ((n + 1 : Nat) : ℝ) ^ 2 = (n : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hdiff : (Real.sqrt ((n + 1 : Nat) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : Nat) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by nlinarith only [hsq1, hsq0]
      have hsum : Real.sqrt ((n + 1 : Nat) : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n + 1 : Nat) : ℝ) := by linarith
      nlinarith only [hdiff, hsum, hle, hpos]
    linarith

theorem factNat_eq (n : Nat) : factNat n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factNat, Nat.factorial_succ, ih]

theorem zPow48Hi_ge (z48 : Nat) (R : Nat) :
    ∀ (acc : Nat) (a z : ℝ),
      0 ≤ z → z ≤ (z48 : ℝ) / Q48R →
      0 ≤ a → a ≤ (acc : ℝ) / Q48R →
      a * z ^ R ≤ (zPow48Hi z48 R acc : ℝ) / Q48R := by
  induction R with
  | zero => intro acc a z _ _ _ ha; simpa [zPow48Hi] using ha
  | succ r ih =>
    intro acc a z hz0 hzle ha0 hale
    unfold zPow48Hi
    set acc' := Nat.add (Nat.shiftRight (Nat.mul acc z48) 48) 1
    have hstep : a * z ≤ (acc' : ℝ) / Q48R := by
      have h1 : a * z ≤ ((acc : ℝ) / Q48R) * ((z48 : ℝ) / Q48R) := mul_le_mul hale hzle hz0 (by positivity)
      have h2 := (nat_shiftRight_bounds (acc * z48) 48).2
      have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
      rw [h48] at h2
      have h3 : ((acc : ℝ) / Q48R) * ((z48 : ℝ) / Q48R) ≤ (acc' : ℝ) / Q48R := by
        rw [div_mul_div_comm, ← div_div]
        refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
        dsimp only [acc']; rw [nat_add_eq, nat_mul_eq]; push_cast at h2 ⊢; linarith
      exact h1.trans h3
    have hrec := ih acc' (a * z) z hz0 hzle (mul_nonneg ha0 hz0) hstep
    simpa [pow_succ', mul_assoc] using hrec

/-- Dirichlet term `n^{-1/2 - i t} = (1 / √n) * e^{-i t log n}` for `n ≥ 1`. -/
noncomputable def dirTerm (t : ℝ) (n : Nat) : ℂ :=
  ((1 / Real.sqrt n : ℝ) : ℂ) * expI (-t * Real.log n)

theorem cpow_neg_half_add_I_mul_eq_dirTerm (t : ℝ) {n : Nat} (hn : 1 ≤ n) :
    (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ))) = dirTerm t n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnPos.le]
  have hsplit : (Real.log (n : ℝ) : ℂ) * -(1 / 2 + Complex.I * (t : ℂ)) =
      ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + Complex.I * ((-t * Real.log (n : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  unfold dirTerm expI
  congr 1
  congr 1
  rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnPos, one_div]
  congr 1; ring

theorem dirTerm_one (t : ℝ) : dirTerm t 1 = 1 := by
  simp [dirTerm, expI_zero]

theorem dirTerm_mul (t : ℝ) {p m : Nat} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    dirTerm t (p * m) = dirTerm t p * dirTerm t m := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  unfold dirTerm
  rw [Nat.cast_mul, Real.sqrt_mul hp0.le, Real.log_mul hp0.ne' hm0.ne']
  rw [show -t * (Real.log p + Real.log m) = (-t * Real.log p) + (-t * Real.log m) by ring, expI_add]
  push_cast; ring

theorem norm_dirTerm (t : ℝ) {n : Nat} (hn : 1 ≤ n) :
    ‖dirTerm t n‖ = 1 / Real.sqrt n := by
  unfold dirTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_expI, mul_one]

theorem headSumC_eq_sum_dirTerm (t : ℝ) (ν : Nat) :
    BSN.headSumC (1 / 2 + Complex.I * (t : ℂ)) (ν + 1) =
      ∑ n ∈ Finset.Icc 1 ν, dirTerm t n := by
  have hIco : Finset.Ico 1 (ν + 1) = Finset.Icc 1 ν := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  unfold BSN.headSumC
  rw [hIco]
  refine Finset.sum_congr rfl fun n hn => cpow_neg_half_add_I_mul_eq_dirTerm t (Finset.mem_Icc.mp hn).1

/-! ### 2. Unified 64-Step Chirp Drift Bound & `buildBluesteinCore` Soundness -/

/-- Unified 64-step quadratic chirp recurrence error bound (covers BOTH `+` `convChirp` AND `-` `preChirp`!). -/
theorem chirp_recurrence_step {z w step2 : CN48} {θz θw θ2 ez ew e2 : ℝ}
    (hez : 0 ≤ ez) (hew : 0 ≤ ew) (he2 : 0 ≤ e2)
    (hezSmall : ez ≤ 1 / 1000000) (hewSmall : ew ≤ 100000 / Q48R) (he2Small : e2 ≤ 100000 / Q48R)
    (hz : ‖cn48Val z - expI θz‖ ≤ ez)
    (hw : ‖cn48Val w - expI θw‖ ≤ ew)
    (h2 : ‖cn48Val step2 - expI θ2‖ ≤ e2) :
    ‖cn48Val (CN48.mul z w) - expI (θz + θw)‖ ≤ ez + ew + 5 / Q48R ∧
    ‖cn48Val (CN48.mul w step2) - expI (θw + θ2)‖ ≤ ew + e2 + 5 / Q48R := by
  have hq100 : (100000 : ℝ) / Q48R ≤ 1 / 1000000 := by unfold Q48R Q48; norm_num
  have hnormZ : ‖cn48Val z‖ ≤ 1 + 1 / 1000000 := by
    have := norm_sub_norm_le (cn48Val z) (expI θz); rw [norm_expI] at this; linarith
  have hnormW : ‖cn48Val w‖ ≤ 1 + 1 / 1000000 := by
    have := norm_sub_norm_le (cn48Val w) (expI θw); rw [norm_expI] at this; linarith
  have hnorm2 : ‖cn48Val step2‖ ≤ 1 + 1 / 1000000 := by
    have := norm_sub_norm_le (cn48Val step2) (expI θ2); rw [norm_expI] at this; linarith
  have hzC : |n48Val z.re| ≤ 20 ∧ |n48Val z.im| ≤ 20 :=
    ⟨(Complex.abs_re_le_norm (cn48Val z)).trans (by linarith),
     (Complex.abs_im_le_norm (cn48Val z)).trans (by linarith)⟩
  have hwC : |n48Val w.re| ≤ 20 ∧ |n48Val w.im| ≤ 20 :=
    ⟨(Complex.abs_re_le_norm (cn48Val w)).trans (by linarith),
     (Complex.abs_im_le_norm (cn48Val w)).trans (by linarith)⟩
  have h2C : |n48Val step2.re| ≤ 20 ∧ |n48Val step2.im| ≤ 20 :=
    ⟨(Complex.abs_re_le_norm (cn48Val step2)).trans (by linarith),
     (Complex.abs_im_le_norm (cn48Val step2)).trans (by linarith)⟩
  have hmul1 := norm_CN48_mul_sub_le hzC hwC
  have hmul2 := norm_CN48_mul_sub_le hwC h2C
  have hprod : ∀ (u v ue ve : ℂ) (eu ev : ℝ), ‖ue‖ = 1 → ‖ve‖ = 1 →
      ‖u - ue‖ ≤ eu → ‖v - ve‖ ≤ ev → ‖u‖ ≤ 1 + 1 / 1000000 → ev ≤ 100000 / Q48R →
      ‖u * v - ue * ve‖ ≤ eu + ev + 1 / Q48R := by
    intro u v ue ve eu ev _ hve hu hv huB hevB
    have hsp : u * v - ue * ve = (u - ue) * ve + u * (v - ve) := by ring
    rw [hsp]
    have h1 : ‖u‖ * ‖v - ve‖ ≤ (1 + 1 / 1000000) * ev := mul_le_mul huB hv (norm_nonneg _) (by norm_num)
    have h2 : (1 / 1000000 : ℝ) * ev ≤ 1 / Q48R := by
      calc (1 / 1000000 : ℝ) * ev ≤ (1 / 1000000) * (100000 / Q48R) := mul_le_mul_of_nonneg_left hevB (by norm_num)
        _ ≤ 1 / Q48R := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    calc _ ≤ ‖(u - ue) * ve‖ + ‖u * (v - ve)‖ := norm_add_le _ _
      _ = ‖u - ue‖ * 1 + ‖u‖ * ‖v - ve‖ := by rw [norm_mul, norm_mul, hve]
      _ ≤ eu + ev + 1 / Q48R := by linarith
  have hzw := hprod (cn48Val z) (cn48Val w) (expI θz) (expI θw) ez ew (norm_expI _) (norm_expI _) hz hw hnormZ hewSmall
  have hw2 := hprod (cn48Val w) (cn48Val step2) (expI θw) (expI θ2) ew e2 (norm_expI _) (norm_expI _) hw h2 hnormW he2Small
  constructor
  · rw [expI_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (cn48Val z * cn48Val w) _).trans (by linarith)
  · rw [expI_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (cn48Val w * cn48Val step2) _).trans (by linarith)

/-- `encodeChirpSlot` extracts a `264`-bit slot with `Q30` rounding error `≤ 1.42 / Q30R`. -/
private theorem encodeChirpSlot_spec {z : CN48} {slot : Nat} (h : encodeChirpSlot z = some slot) :
    ∃ cr ci : Nat,
      cr ≤ KRON_BC2 ∧ ci ≤ KRON_BC2 ∧
      slot = cr + ci * 2 ^ 88 ∧
      ‖(⟨((cr : ℝ) - (KRON_BC : ℝ)) / Q30R, ((ci : ℝ) - (KRON_BC : ℝ)) / Q30R⟩ : ℂ) - cn48Val z‖ ≤ 1.42 / Q30R := by
  unfold encodeChirpSlot at h; dsimp only at h
  split_ifs at h with hc
  · simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨hloR, hhiR⟩, hloI⟩, hhiI⟩
    have hloRN : KRON_LO_C ≤ Nat.shiftRight z.re 18 := Nat.le_of_ble_eq_true hloR
    have hhiRN : Nat.shiftRight z.re 18 ≤ KRON_HI_C := Nat.le_of_ble_eq_true hhiR
    have hloIN : KRON_LO_C ≤ Nat.shiftRight z.im 18 := Nat.le_of_ble_eq_true hloI
    have hhiIN : Nat.shiftRight z.im 18 ≤ KRON_HI_C := Nat.le_of_ble_eq_true hhiI
    refine ⟨Nat.sub (Nat.shiftRight z.re 18) KRON_LO_C, Nat.sub (Nat.shiftRight z.im 18) KRON_LO_C,
      by simp only [nat_sub_eq]; unfold KRON_LO_C KRON_HI_C KRON_BC2 at *; omega,
      by simp only [nat_sub_eq]; unfold KRON_LO_C KRON_HI_C KRON_BC2 at *; omega,
      by rw [← h, nat_add_eq, nat_shiftLeft_mul], ?_⟩
    have hcoord : ∀ (v : Nat), KRON_LO_C ≤ Nat.shiftRight v 18 →
        |(((Nat.sub (Nat.shiftRight v 18) KRON_LO_C : Nat) : ℝ) - (KRON_BC : ℝ)) / Q30R - n48Val v| ≤ 1 / Q30R := by
      intro v hlo
      have hsh := abs_nat_shiftRight_sub_le v 18
      have hB : (KRON_LO_C : ℝ) + (KRON_BC : ℝ) = B48R / ((2 ^ 18 : Nat) : ℝ) := by
        unfold KRON_LO_C KRON_BC B48R B48; norm_num
      have hQ : Q30R * ((2 ^ 18 : Nat) : ℝ) = Q48R := by unfold Q30R Q48R Q48; norm_num
      have hcast : (((Nat.sub (Nat.shiftRight v 18) KRON_LO_C : Nat) : ℝ) - (KRON_BC : ℝ)) / Q30R - n48Val v =
          (((Nat.shiftRight v 18 : Nat) : ℝ) - (v : ℝ) / ((2 ^ 18 : Nat) : ℝ)) / Q30R := by
        change (((Nat.shiftRight v 18 - KRON_LO_C : Nat) : ℝ) - (KRON_BC : ℝ)) / Q30R - ((v : ℝ) - B48R) / Q48R = _
        rw [Nat.cast_sub hlo, ← hQ]
        have h18 : ((2 ^ 18 : Nat) : ℝ) ≠ 0 := by positivity
        have hB' : B48R = ((KRON_LO_C : ℝ) + (KRON_BC : ℝ)) * ((2 ^ 18 : Nat) : ℝ) := by
          rw [hB, div_mul_cancel₀ _ h18]
        rw [hB']; field_simp [Q30R_pos.ne', h18]; ring
      rw [hcast, abs_div, abs_of_pos Q30R_pos]
      exact div_le_div_of_nonneg_right hsh Q30R_pos.le
    refine (complex_norm_le_sqrt2_of_coords (ε := 1 / Q30R) (by positivity) ?_ ?_).trans_eq (mul_one_div 1.42 Q30R)
    · exact hcoord z.re hloRN
    · exact hcoord z.im hloIN

private theorem chirpChunkAux_spec {beta96 : Nat} {step2 : CN48}
    (hstep : ‖cn48Val step2 - expI (2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R) :
    ∀ (rem s : Nat) (d0 : ℤ) (z w : CN48) (chunk out : Nat),
      s + rem ≤ 64 →
      ‖cn48Val w - expI (((beta96 : ℝ) / Q96R) * (2 * (d0 + (s : ℤ) : ℤ) + 1 : ℝ))‖ ≤
        (320 + 325 * (s : ℝ)) / Q48R →
      ‖cn48Val z - expI (((beta96 : ℝ) / Q96R) * ((d0 + (s : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤
        (320 + 325 * (s : ℝ) + 163 * (s : ℝ) ^ 2) / Q48R →
      chirpChunkAux step2 rem (s * KRON_SLOT) z w chunk = some out →
      ∃ cRe cIm : Nat → Nat,
        out = chunk + ∑ i ∈ range rem, (cRe i + cIm i * 2 ^ 88) * (2 ^ 264) ^ (s + i) ∧
        (∀ i < rem, cRe i ≤ KRON_BC2 ∧ cIm i ≤ KRON_BC2) ∧
        (∀ i < rem,
          ‖(⟨((cRe i : ℝ) - (KRON_BC : ℝ)) / Q30R, ((cIm i : ℝ) - (KRON_BC : ℝ)) / Q30R⟩ : ℂ) -
            expI (((beta96 : ℝ) / Q96R) * ((d0 + (s + i : Nat) : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R) := by
  intro rem
  induction rem with
  | zero =>
    intro s d0 z w chunk out _ _ _ h
    simp only [chirpChunkAux, Option.some.injEq] at h
    exact ⟨fun _ => 0, fun _ => 0, by simp [h], fun _ hi => by omega, fun _ hi => by omega⟩
  | succ rem ih =>
    intro s d0 z w chunk out hle hw hz h
    unfold chirpChunkAux at h
    cases hs : encodeChirpSlot z with
    | none => simp [hs] at h
    | some slot =>
      simp only [hs] at h
      obtain ⟨cr0, ci0, hcr0, hci0, hslotEq, hslotErr⟩ := encodeChirpSlot_spec hs
      have hsLe63 : (s : ℝ) ≤ 63 := by exact_mod_cast (show s ≤ 63 by omega)
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hezSm : (320 + 325 * (s : ℝ) + 163 * (s : ℝ) ^ 2) / Q48R ≤ 1 / 1000000 := by
        have h1 : 320 + 325 * (s : ℝ) + 163 * (s : ℝ) ^ 2 ≤ 320 + 325 * 63 + 163 * 63 ^ 2 := by
          have : (s : ℝ) ^ 2 ≤ 63 ^ 2 := pow_le_pow_left₀ hs0 hsLe63 2
          linarith
        calc _ ≤ (320 + 325 * 63 + 163 * 63 ^ 2) / Q48R := div_le_div_of_nonneg_right h1 Q48R_pos.le
          _ ≤ 1 / 1000000 := by unfold Q48R Q48; norm_num
      have hewSm : (320 + 325 * (s : ℝ)) / Q48R ≤ 100000 / Q48R :=
        div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
      have he2Sm : (320 : ℝ) / Q48R ≤ 100000 / Q48R :=
        div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      have ⟨hzw, hw2⟩ := chirp_recurrence_step (by positivity) (by positivity) (by positivity)
        hezSm hewSm he2Sm hz hw hstep
      have hnextZ : ‖cn48Val (CN48.mul z w) -
          expI (((beta96 : ℝ) / Q96R) * ((d0 + ((s + 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤
          (320 + 325 * ((s + 1 : Nat) : ℝ) + 163 * ((s + 1 : Nat) : ℝ) ^ 2) / Q48R := by
        have hθ : ((beta96 : ℝ) / Q96R) * ((d0 + (s : ℤ) : ℤ) : ℝ) ^ 2 +
            ((beta96 : ℝ) / Q96R) * (2 * (d0 + (s : ℤ) : ℤ) + 1 : ℝ) =
            ((beta96 : ℝ) / Q96R) * ((d0 + ((s + 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2 := by push_cast; ring
        rw [hθ] at hzw
        refine hzw.trans ?_
        rw [← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
        push_cast; nlinarith only [hs0]
      have hnextW : ‖cn48Val (CN48.mul w step2) -
          expI (((beta96 : ℝ) / Q96R) * (2 * (d0 + ((s + 1 : Nat) : ℤ) : ℤ) + 1 : ℝ))‖ ≤
          (320 + 325 * ((s + 1 : Nat) : ℝ)) / Q48R := by
        have hθ : ((beta96 : ℝ) / Q96R) * (2 * (d0 + (s : ℤ) : ℤ) + 1 : ℝ) +
            2 * ((beta96 : ℝ) / Q96R) =
            ((beta96 : ℝ) / Q96R) * (2 * (d0 + ((s + 1 : Nat) : ℤ) : ℤ) + 1 : ℝ) := by push_cast; ring
        rw [hθ] at hw2
        refine hw2.trans ?_
        rw [← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
        push_cast; linarith
      have hshEq : Nat.add (s * KRON_SLOT) KRON_SLOT = (s + 1) * KRON_SLOT := by
        change s * KRON_SLOT + KRON_SLOT = (s + 1) * KRON_SLOT; ring
      rw [hshEq] at h
      obtain ⟨cRe', cIm', hout, hbc', herr'⟩ :=
        ih (s + 1) d0 (CN48.mul z w) (CN48.mul w step2)
          (Nat.add chunk (Nat.shiftLeft slot (s * KRON_SLOT))) out (by omega) hnextW hnextZ h
      refine ⟨fun i => if i = 0 then cr0 else cRe' (i - 1),
              fun i => if i = 0 then ci0 else cIm' (i - 1), ?_, ?_, ?_⟩
      · rw [hout, Finset.sum_range_succ']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.add_zero]
        have hsh0 : Nat.shiftLeft slot (s * KRON_SLOT) = (cr0 + ci0 * 2 ^ 88) * (2 ^ 264) ^ s := by
          rw [hslotEq, nat_shiftLeft_mul, show s * KRON_SLOT = 264 * s by unfold KRON_SLOT; ring, pow_mul]
        change chunk + Nat.shiftLeft slot (s * KRON_SLOT) + _ = _
        rw [hsh0]
        have hsumEq : ∑ i ∈ range rem, (cRe' i + cIm' i * 2 ^ 88) * (2 ^ 264) ^ (s + 1 + i) =
            ∑ i ∈ range rem, (cRe' i + cIm' i * 2 ^ 88) * (2 ^ 264) ^ (s + (i + 1)) :=
          Finset.sum_congr rfl fun i _ => by rw [show s + 1 + i = s + (i + 1) by omega]
        rw [hsumEq]; ring
      · intro i hi
        cases i with
        | zero => exact ⟨hcr0, hci0⟩
        | succ j => exact hbc' j (by omega)
      · intro i hi
        cases i with
        | zero =>
          simp only [↓reduceIte, Nat.add_zero]
          have hzQ30 : (320 + 325 * (s : ℝ) + 163 * (s : ℝ) ^ 2) / Q48R ≤ 2.63 / Q30R := by
            have h1 : 320 + 325 * (s : ℝ) + 163 * (s : ℝ) ^ 2 ≤ 320 + 325 * 63 + 163 * 63 ^ 2 := by
              have : (s : ℝ) ^ 2 ≤ 63 ^ 2 := pow_le_pow_left₀ hs0 hsLe63 2
              linarith
            calc _ ≤ (320 + 325 * 63 + 163 * 63 ^ 2) / Q48R := div_le_div_of_nonneg_right h1 Q48R_pos.le
              _ ≤ 2.63 / Q30R := by unfold Q48R Q48 Q30R; norm_num
          have htri := norm_sub_le_norm_sub_add_norm_sub
            (⟨((cr0 : ℝ) - (KRON_BC : ℝ)) / Q30R, ((ci0 : ℝ) - (KRON_BC : ℝ)) / Q30R⟩ : ℂ)
            (cn48Val z) (expI (((beta96 : ℝ) / Q96R) * ((d0 + (s : ℤ) : ℤ) : ℝ) ^ 2))
          have hadd : 1.42 / Q30R + 2.63 / Q30R = 4.05 / Q30R := by ring
          linarith
        | succ j =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hrec := herr' j (by omega)
          rwa [show s + 1 + j = s + (j + 1) by omega] at hrec

private theorem buildConvChirpChunksAux_spec {beta96 offset : Nat} {step2 : CN48}
    (hbeta : beta96 ≤ 2 ^ 99) (hoff : offset ≤ 2 ^ 17)
    (hstep : ‖cn48Val step2 - expI (2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R) :
    ∀ (fuel total j : Nat) (chRev chunks : List Nat),
      total ≤ 64 * fuel → j + total ≤ 2 ^ 17 →
      buildConvChirpChunksAux beta96 step2 offset fuel total j chRev = some chunks →
      ∃ tail : List Nat, chunks = chRev.reverse ++ tail ∧
        tail.length = (total + 63) / 64 ∧
        ∃ cRe cIm : Nat → Nat,
          polyVal (2 ^ (64 * KRON_SLOT)) tail =
            ∑ i ∈ range total, (cRe i + cIm i * 2 ^ 88) * (2 ^ 264) ^ i ∧
          (∀ i < total, cRe i ≤ KRON_BC2 ∧ cIm i ≤ KRON_BC2) ∧
          (∀ i < total,
            ‖(⟨((cRe i : ℝ) - (KRON_BC : ℝ)) / Q30R, ((cIm i : ℝ) - (KRON_BC : ℝ)) / Q30R⟩ : ℂ) -
              expI (((beta96 : ℝ) / Q96R) * (((j + i : Nat) : ℤ) - (offset : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R) := by
  intro fuel
  induction fuel with
  | zero =>
    intro total j chRev chunks htot _ h
    have ht0 : total = 0 := by omega
    subst ht0
    simp only [buildConvChirpChunksAux, Option.some.injEq] at h
    exact ⟨[], by simp [h], rfl, fun _ => 0, fun _ => 0, by simp [polyVal],
      fun _ hi => by omega, fun _ hi => by omega⟩
  | succ fuel ih =>
    intro total j chRev chunks htot hjLim h
    cases total with
    | zero =>
      simp only [buildConvChirpChunksAux, Option.some.injEq] at h
      exact ⟨[], by simp [h], rfl, fun _ => 0, fun _ => 0, by simp [polyVal],
        fun _ hi => by omega, fun _ hi => by omega⟩
    | succ total' =>
      rw [buildConvChirpChunksAux.eq_3 _ _ _ _ _ _ _ (Nat.succ_ne_zero total')] at h
      set total := total' + 1
      set blk := if Nat.ble total 64 then total else 64
      set dAbs := if Nat.ble offset j then Nat.sub j offset else Nat.sub offset j
      set a0 := Nat.mul beta96 (Nat.mul dAbs dAbs)
      set cs0 := cosSinPos48 a0
      set cw0 := if Nat.ble offset j then
          cosSinPos48 (Nat.mul beta96 (Nat.add (Nat.mul 2 dAbs) 1))
        else cosSinNeg48 (Nat.mul beta96 (Nat.sub (Nat.mul 2 dAbs) 1))
      cases hch : chirpChunkAux step2 blk 0 cs0 cw0 0 with
      | none => simp only [hch] at h; cases h
      | some chunk =>
        simp only [hch] at h
        have hblkLe : blk ≤ 64 := by
          dsimp only [blk]; split_ifs with hb
          · exact Nat.le_of_ble_eq_true hb
          · exact le_rfl
        have hblkPos : 0 < blk := by
          dsimp only [blk]; split_ifs <;> omega
        have hblkLeTot : blk ≤ total := by
          dsimp only [blk]; split_ifs with hb
          · exact le_rfl
          · have : ¬ (total ≤ 64) := fun hc => hb (Nat.ble_eq.mpr hc)
            omega
        have hdAbsLe : dAbs ≤ 2 ^ 17 := by
          dsimp only [dAbs]; split_ifs <;> simp only [nat_sub_eq] <;> omega
        have ha0Le : a0 ≤ 2 ^ 140 := by
          dsimp only [a0]; simp only [nat_mul_eq]
          have hsq : dAbs * dAbs ≤ 2 ^ 17 * 2 ^ 17 := Nat.mul_le_mul hdAbsLe hdAbsLe
          exact (Nat.mul_le_mul hbeta hsq).trans (by norm_num)
        set d0 : ℤ := (j : ℤ) - (offset : ℤ)
        have ha0Eq : ((a0 : ℝ) / Q96R) = ((beta96 : ℝ) / Q96R) * (d0 : ℝ) ^ 2 := by
          dsimp only [a0, d0, dAbs]
          split_ifs with hge
          · have hle : offset ≤ j := Nat.le_of_ble_eq_true hge
            change ((beta96 * ((j - offset) * (j - offset)) : Nat) : ℝ) / Q96R = _
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
          · have hlt : j < offset := by
              have : ¬ (offset ≤ j) := fun hc => hge (Nat.ble_eq.mpr hc); omega
            change ((beta96 * ((offset - j) * (offset - j)) : Nat) : ℝ) / Q96R = _
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le]; push_cast; ring
        have hcs0 : ‖cn48Val cs0 - expI (((beta96 : ℝ) / Q96R) * ((d0 + (0 : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤
            (320 + 325 * (0 : ℝ) + 163 * (0 : ℝ) ^ 2) / Q48R := by
          have ⟨hr, hi⟩ := cosSinPos48_spec ha0Le
          rw [ha0Eq] at hr hi
          have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hr hi
          have h2 : 1.42 * (224 / Q48R) ≤ 320 / Q48R := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
          simpa using h1.trans h2
        have hcw0 : ‖cn48Val cw0 - expI (((beta96 : ℝ) / Q96R) * (2 * (d0 + (0 : ℤ) : ℤ) + 1 : ℝ))‖ ≤
            (320 + 325 * (0 : ℝ)) / Q48R := by
          dsimp only [cw0]
          split_ifs with hge
          · have hle : offset ≤ j := Nat.le_of_ble_eq_true hge
            have hargLe : Nat.mul beta96 (Nat.add (Nat.mul 2 dAbs) 1) ≤ 2 ^ 140 := by
              simp only [nat_mul_eq, nat_add_eq]
              have h2 : 2 * dAbs + 1 ≤ 2 ^ 19 := by omega
              exact (Nat.mul_le_mul hbeta h2).trans (by norm_num)
            have ⟨hr, hi⟩ := cosSinPos48_spec hargLe
            have hargEq : ((Nat.mul beta96 (Nat.add (Nat.mul 2 dAbs) 1) : Nat) : ℝ) / Q96R =
                ((beta96 : ℝ) / Q96R) * (2 * (d0 : ℝ) + 1) := by
              dsimp only [d0, dAbs]; simp only [hge, ite_true]
              change ((beta96 * (2 * (j - offset) + 1) : Nat) : ℝ) / Q96R = _
              rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
            rw [hargEq] at hr hi
            have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hr hi
            have h2 : 1.42 * (224 / Q48R) ≤ 320 / Q48R := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
            simpa using h1.trans h2
          · have hlt : j < offset := by
              have : ¬ (offset ≤ j) := fun hc => hge (Nat.ble_eq.mpr hc); omega
            have hdPos : 1 ≤ dAbs := by
              dsimp only [dAbs]; simp only [hge, Bool.false_eq_true, ite_false, nat_sub_eq]; omega
            have hargLe : Nat.mul beta96 (Nat.sub (Nat.mul 2 dAbs) 1) ≤ 2 ^ 140 := by
              simp only [nat_mul_eq, nat_sub_eq]
              have h2 : 2 * dAbs - 1 ≤ 2 ^ 19 := by omega
              exact (Nat.mul_le_mul hbeta h2).trans (by norm_num)
            have ⟨hr, hi⟩ := cosSinNeg48_spec hargLe
            have hargEq : -(((Nat.mul beta96 (Nat.sub (Nat.mul 2 dAbs) 1) : Nat) : ℝ) / Q96R) =
                ((beta96 : ℝ) / Q96R) * (2 * (d0 : ℝ) + 1) := by
              dsimp only [d0, dAbs]; simp only [hge, Bool.false_eq_true, ite_false]
              change -(((beta96 * (2 * (offset - j) - 1) : Nat) : ℝ) / Q96R) = _
              rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hlt.le]; push_cast; ring
            rw [hargEq] at hr hi
            have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hr hi
            have h2 : 1.42 * (224 / Q48R) ≤ 320 / Q48R := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
            simpa using h1.trans h2
        obtain ⟨cRe0, cIm0, hchunkEq, hbc0, herr0⟩ :=
          chirpChunkAux_spec hstep blk 0 d0 cs0 cw0 0 chunk (by omega) (by simpa using hcw0) (by simpa using hcs0) (by simpa using hch)
        simp only [Nat.zero_add] at hchunkEq herr0
        have hremTot : Nat.sub total blk ≤ 64 * fuel := by
          rw [nat_sub_eq]
          dsimp only [blk]; split_ifs with hb
          · omega
          · omega
        have hjLimNext : Nat.add j blk + Nat.sub total blk ≤ 2 ^ 17 := by
          rw [nat_add_eq, nat_sub_eq]; omega
        obtain ⟨tail', hchEq, hlen', cRe1, cIm1, hpoly1, hbc1, herr1⟩ :=
          ih (Nat.sub total blk) (Nat.add j blk) (chunk :: chRev) chunks hremTot hjLimNext h
        refine ⟨chunk :: tail', ?_, ?_,
          fun i => if i < blk then cRe0 i else cRe1 (i - blk),
          fun i => if i < blk then cIm0 i else cIm1 (i - blk), ?_, ?_, ?_⟩
        · rw [hchEq, List.reverse_cons, List.append_assoc]; simp
        · simp only [List.length_cons, hlen']
          dsimp only [blk]; split_ifs with hb
          · have : total ≤ 64 := Nat.le_of_ble_eq_true hb
            have h1 : Nat.sub total total = 0 := Nat.sub_self total
            rw [h1]; omega
          · have : 64 < total := by have : ¬ (total ≤ 64) := fun hc => hb (Nat.ble_eq.mpr hc); omega
            change (total - 64 + 63) / 64 + 1 = (total + 63) / 64; omega
        · simp only [polyVal, hchunkEq, hpoly1]
          have hblkSplit : total = blk + Nat.sub total blk := by rw [nat_sub_eq]; omega
          conv_rhs => rw [hblkSplit, Finset.sum_range_add]
          have hleft : ∑ i ∈ range blk, ((if i < blk then cRe0 i else cRe1 (i - blk)) +
              (if i < blk then cIm0 i else cIm1 (i - blk)) * 2 ^ 88) * (2 ^ 264) ^ i =
              ∑ i ∈ range blk, (cRe0 i + cIm0 i * 2 ^ 88) * (2 ^ 264) ^ i :=
            Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
          rw [hleft]; congr 1
          by_cases hrem0 : Nat.sub total blk = 0
          · rw [hrem0]; simp only [Finset.sum_range_zero, mul_zero]
          · have hblk64 : blk = 64 := by
              dsimp only [blk]; split_ifs with hb
              · exfalso; apply hrem0; dsimp only [blk]; rw [if_pos hb]; exact Nat.sub_self total
              · rfl
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hnot : ¬ (blk + i < blk) := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
            rw [hblk64, pow_add, show 2 ^ (64 * KRON_SLOT) = (2 ^ 264) ^ 64 by
              unfold KRON_SLOT; rw [mul_comm, pow_mul]]
            ring
        · intro i hi; dsimp only
          split_ifs with hlt
          · exact hbc0 i hlt
          · exact hbc1 (i - blk) (by rw [nat_sub_eq]; omega)
        · intro i hi; dsimp only
          split_ifs with hlt
          · have h0 := herr0 i hlt
            convert h0 using 3; dsimp only [d0]; push_cast; ring
          · have h1 := herr1 (i - blk) (by rw [nat_sub_eq]; omega)
            convert h1 using 3
            have : j + i = Nat.add j blk + (i - blk) := by rw [nat_add_eq]; omega
            rw [this]

private theorem buildBluesteinCore_body {K M cIdx beta96 L offset fuelPack : Nat}
    {step2Neg step2Pos : CN48} {core : BluesteinCore}
    (h : (match buildConvChirpChunksAux beta96 step2Pos offset (Nat.div (Nat.add L 63) 64) L 0 [] with
          | none => none
          | some chunks =>
            let pConv := packBottomUpAux fuelPack (Nat.mul 64 KRON_SLOT) chunks
            let onesK := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264
            some ⟨K, M, cIdx, beta96, step2Neg, pConv, Nat.mul onesK pConv⟩) = some core) :
    ∃ chunks,
      buildConvChirpChunksAux beta96 step2Pos offset (Nat.div (Nat.add L 63) 64) L 0 [] = some chunks ∧
      core.K = K ∧ core.M = M ∧ core.cIdx = cIdx ∧ core.beta96 = beta96 ∧
      core.step2Neg = step2Neg ∧
      core.pConv = packBottomUpAux fuelPack (Nat.mul 64 KRON_SLOT) chunks ∧
      core.wConv = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264 * core.pConv := by
  cases hch : buildConvChirpChunksAux beta96 step2Pos offset (Nat.div (Nat.add L 63) 64) L 0 [] with
  | none => simp only [hch] at h; cases h
  | some chunks =>
    simp only [hch, Option.some.injEq] at h
    subst core
    exact ⟨chunks, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nat_mul_eq _ _⟩

/-- Soundness of `buildBluesteinCore`: exact 264-bit Kronecker encoding of `e^{+i β (j - offset)^2}`
    and `wConv = onesK * pConv` with complex error `≤ 4.05 / Q30R`. -/
theorem buildBluesteinCore_spec {alpha96 K M cIdx : Nat} {core : BluesteinCore}
    (h : buildBluesteinCore alpha96 K M cIdx = some core) :
    1 ≤ K ∧ K ≤ 65536 ∧ 1 ≤ M ∧ M ≤ 65536 ∧ cIdx < M ∧ alpha96 ≤ 2 ^ 100 ∧
    core.K = K ∧ core.M = M ∧ core.cIdx = cIdx ∧
    core.beta96 = Nat.shiftRight alpha96 1 ∧
    core.step2Neg = cosSinNeg48 alpha96 ∧
    ∃ cRe cIm : Nat → Nat,
      core.pConv = ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j ∧
      core.wConv = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264 * core.pConv ∧
      (∀ j < K + M - 1, cRe j ≤ KRON_BC2 ∧ cIm j ≤ KRON_BC2) ∧
      (∀ j < K + M - 1,
        ‖(⟨((cRe j : ℝ) - (KRON_BC : ℝ)) / Q30R, ((cIm j : ℝ) - (KRON_BC : ℝ)) / Q30R⟩ : ℂ) -
          expI (((core.beta96 : ℝ) / Q96R) * (((j : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤
          4.05 / Q30R) := by
  unfold buildBluesteinCore at h
  by_cases hbad : (!(Nat.ble 1 K && Nat.ble K 65536 && Nat.ble 1 M && Nat.ble M 65536 &&
       Nat.blt cIdx M && Nat.ble alpha96 (Nat.shiftLeft 1 100))) = true
  · rw [if_pos hbad] at h; cases h
  · rw [if_neg hbad] at h
    have hok : (Nat.ble 1 K && Nat.ble K 65536 && Nat.ble 1 M && Nat.ble M 65536 &&
        Nat.blt cIdx M && Nat.ble alpha96 (Nat.shiftLeft 1 100)) = true := by
      cases hc : (Nat.ble 1 K && Nat.ble K 65536 && Nat.ble 1 M && Nat.ble M 65536 &&
        Nat.blt cIdx M && Nat.ble alpha96 (Nat.shiftLeft 1 100))
      · rw [hc] at hbad; exact absurd rfl hbad
      · rfl
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨hK1, hKmax⟩, hM1⟩, hMmax⟩, hcLt⟩, hAlpha⟩
    have hK1N : 1 ≤ K := Nat.le_of_ble_eq_true hK1
    have hKmaxN : K ≤ 65536 := Nat.le_of_ble_eq_true hKmax
    have hM1N : 1 ≤ M := Nat.le_of_ble_eq_true hM1
    have hMmaxN : M ≤ 65536 := Nat.le_of_ble_eq_true hMmax
    have hcLtN : cIdx < M := Nat.blt_eq.mp hcLt
    have hAlphaN : alpha96 ≤ 2 ^ 100 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true hAlpha
    set beta96 := Nat.shiftRight alpha96 1
    set L := Nat.sub (Nat.add K M) 1
    set offset := Nat.sub (Nat.add cIdx K) 1
    obtain ⟨chunks, hch, hK, hM, hcI, hB, hSN, hPC, hWC⟩ := buildBluesteinCore_body (fuelPack := 16) h
    have hbetaLe : beta96 ≤ 2 ^ 99 := by
      dsimp only [beta96]; rw [nat_shiftRight_div]; omega
    have hstepPos : ‖cn48Val (cosSinPos48 alpha96) - expI (2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R := by
      have ⟨hr, hi⟩ := cosSinPos48_spec (hAlphaN.trans (by norm_num))
      have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hr hi
      have hdiff : |(alpha96 : ℝ) / Q96R - 2 * ((beta96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
        have hb : alpha96 = 2 * beta96 + alpha96 % 2 := by
          dsimp only [beta96]; rw [nat_shiftRight_div, pow_one]; omega
        have hmod : (alpha96 % 2 : Nat) ≤ 1 := by omega
        have hcastA : (alpha96 : ℝ) = 2 * (beta96 : ℝ) + ((alpha96 % 2 : Nat) : ℝ) := by
          exact_mod_cast hb
        rw [show (alpha96 : ℝ) / Q96R - 2 * ((beta96 : ℝ) / Q96R) = ((alpha96 % 2 : Nat) : ℝ) / Q96R by
          rw [hcastA]; ring]
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmod) Q96R_pos.le
      have h2 := (norm_expI_sub_expI_le ((alpha96 : ℝ) / Q96R) (2 * ((beta96 : ℝ) / Q96R))).trans hdiff
      have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := by unfold Q96R Q48R Q48; norm_num
      have h3 : 1.42 * (224 / Q48R) + 1 / Q48R ≤ 320 / Q48R := by
        rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (cosSinPos48 alpha96))
        (expI ((alpha96 : ℝ) / Q96R)) (expI (2 * ((beta96 : ℝ) / Q96R)))
      linarith
    have hoffLe : offset ≤ 2 ^ 17 := by dsimp only [offset]; rw [nat_sub_eq, nat_add_eq]; omega
    have hLFuel : L ≤ 64 * Nat.div (Nat.add L 63) 64 := by
      change L ≤ 64 * ((L + 63) / 64); omega
    have hLLim : 0 + L ≤ 2 ^ 17 := by dsimp only [L]; rw [nat_sub_eq, nat_add_eq]; omega
    obtain ⟨tail, hchunksEq, hlen, cRe, cIm, hpoly, hbc, herr⟩ :=
      buildConvChirpChunksAux_spec hbetaLe hoffLe hstepPos
        (Nat.div (Nat.add L 63) 64) L 0 [] chunks hLFuel hLLim hch
    simp only [List.reverse_nil, List.nil_append] at hchunksEq
    have hlenLe : tail.length ≤ 2 ^ 16 := by
      clear h hch hPC hWC hpoly hbc herr hstepPos
      rw [hlen]; dsimp only [L]; rw [nat_sub_eq, nat_add_eq]; omega
    have hpack := packBottomUpAux_eq 16 (Nat.mul 64 KRON_SLOT) tail hlenLe
    clear h hch hstepPos
    refine ⟨hK1N, hKmaxN, hM1N, hMmaxN, hcLtN, hAlphaN, hK, hM, hcI, hB, hSN,
      cRe, cIm, ?_, hWC, ?_, ?_⟩
    · rw [hPC, hchunksEq, hpack]; rw [nat_mul_eq, hpoly]; simp only [L, nat_sub_eq, nat_add_eq]
    · intro j hj; exact hbc j (by simpa only [L, nat_sub_eq, nat_add_eq] using hj)
    · intro j hj
      rw [hB]
      have h1 := herr j (by simpa only [L, nat_sub_eq, nat_add_eq] using hj)
      have harg : (((0 + j : Nat) : ℤ) - (offset : ℤ) : ℝ) =
          (((j : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) := by
        dsimp only [offset]; rw [Nat.zero_add, nat_sub_eq, nat_add_eq, Int.cast_sub]
      rw [harg] at h1
      exact h1

/-! ### 3. `FreqTree4`, Multiplicative Sieve (`nextFreqEntry`), Binning & Kronecker Convolution -/

def _root_.Buthe.StageTwo.Opt.OSKernel.FreqTree4.Full : Nat → FreqTree4 → Prop
  | 0, .leaf _ => True
  | d + 1, .node c0 c1 c2 c3 => c0.Full d ∧ c1.Full d ∧ c2.Full d ∧ c3.Full d
  | _, _ => False

theorem FreqTree4.empty_full : ∀ d, (FreqTree4.empty d).Full d
  | 0 => trivial
  | d + 1 => let h := FreqTree4.empty_full d; ⟨h, h, h, h⟩

theorem FreqTree4.set_full : ∀ d (t : FreqTree4) idx e, t.Full d → (t.set d idx e).Full d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node c0 c1 c2 c3, idx, e, ⟨h0, h1, h2, h3⟩ => by
    unfold FreqTree4.set
    have hmod : Nat.land idx 3 = idx % 4 := by simpa using nat_land_mask idx 2
    rw [hmod]
    have hlt : idx % 4 < 4 := Nat.mod_lt idx (by decide)
    match h : idx % 4 with
    | 0 => exact ⟨set_full d c0 _ e h0, h1, h2, h3⟩
    | 1 => exact ⟨h0, set_full d c1 _ e h1, h2, h3⟩
    | 2 => exact ⟨h0, h1, set_full d c2 _ e h2, h3⟩
    | _ + 3 => exact ⟨h0, h1, h2, set_full d c3 _ e h3⟩
  | 0, .node _ _ _ _, _, _, h => h.elim
  | _ + 1, .leaf _, _, _, h => h.elim

theorem FreqTree4.get_set_eq : ∀ d (t : FreqTree4) idx e,
    t.Full d → idx < 4 ^ d → (t.set d idx e).get d idx = some e
  | 0, .leaf _, _, _, _, _ => rfl
  | d + 1, .node c0 c1 c2 c3, idx, e, ⟨h0, h1, h2, h3⟩, hlt => by
    unfold FreqTree4.set
    have hmod : Nat.land idx 3 = idx % 4 := by simpa using nat_land_mask idx 2
    have hdiv : Nat.shiftRight idx 2 = idx / 4 := by rw [nat_shiftRight_div]; rfl
    have hlt' : idx / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 ^ d * 4 := by rw [pow_succ]
      omega
    rw [hmod]
    match hm : idx % 4 with
    | 0 =>
      simp only [FreqTree4.get, hmod, hm]
      rw [hdiv]; exact get_set_eq d c0 (idx / 4) e h0 hlt'
    | 1 =>
      simp only [FreqTree4.get, hmod, hm]
      rw [hdiv]; exact get_set_eq d c1 (idx / 4) e h1 hlt'
    | 2 =>
      simp only [FreqTree4.get, hmod, hm]
      rw [hdiv]; exact get_set_eq d c2 (idx / 4) e h2 hlt'
    | k + 3 =>
      simp only [FreqTree4.get, hmod, hm]
      rw [hdiv]; exact get_set_eq d c3 (idx / 4) e h3 hlt'
  | 0, .node _ _ _ _, _, _, h, _ => h.elim
  | _ + 1, .leaf _, _, _, h, _ => h.elim

theorem FreqTree4.get_set_ne : ∀ d (t : FreqTree4) i j e,
    t.Full d → i < 4 ^ d → j < 4 ^ d → i ≠ j → (t.set d i e).get d j = t.get d j
  | 0, .leaf _, i, j, _, _, hi, hj, hne => by omega
  | d + 1, .node c0 c1 c2 c3, i, j, e, ⟨h0, h1, h2, h3⟩, hi, hj, hne => by
    unfold FreqTree4.set
    have hmi : Nat.land i 3 = i % 4 := by simpa using nat_land_mask i 2
    have hmj : Nat.land j 3 = j % 4 := by simpa using nat_land_mask j 2
    have hdi : Nat.shiftRight i 2 = i / 4 := by rw [nat_shiftRight_div]; rfl
    have hdj : Nat.shiftRight j 2 = j / 4 := by rw [nat_shiftRight_div]; rfl
    have hi' : i / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 ^ d * 4 := by rw [pow_succ]
      omega
    have hj' : j / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 ^ d * 4 := by rw [pow_succ]
      omega
    have hmiLt : i % 4 < 4 := Nat.mod_lt i (by decide)
    have hmjLt : j % 4 < 4 := Nat.mod_lt j (by decide)
    rw [hmi]
    match h1m : i % 4 with
    | 0 =>
      simp only [FreqTree4.get, hmj]
      match h2m : j % 4 with
      | 0 => rw [hdi, hdj]; exact get_set_ne d c0 (i / 4) (j / 4) e h0 hi' hj' (by omega)
      | 1 | 2 | _ + 3 => rfl
    | 1 =>
      simp only [FreqTree4.get, hmj]
      match h2m : j % 4 with
      | 1 => rw [hdi, hdj]; exact get_set_ne d c1 (i / 4) (j / 4) e h1 hi' hj' (by omega)
      | 0 | 2 | _ + 3 => rfl
    | 2 =>
      simp only [FreqTree4.get, hmj]
      match h2m : j % 4 with
      | 2 => rw [hdi, hdj]; exact get_set_ne d c2 (i / 4) (j / 4) e h2 hi' hj' (by omega)
      | 0 | 1 | _ + 3 => rfl
    | k + 3 =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [FreqTree4.get, hmj]
      match h2m : j % 4 with
      | m + 3 =>
        have hm0 : m = 0 := by omega
        subst hm0
        rw [hdi, hdj]; exact get_set_ne d c3 (i / 4) (j / 4) e h3 hi' hj' (by omega)
      | 0 | 1 | 2 => rfl
  | 0, .node _ _ _ _, _, _, _, h, _, _, _ => h.elim
  | _ + 1, .leaf _, _, _, _, h, _, _, _ => h.elim

/-- Accuracy invariant for one `FreqEntry` at frequency `n ≥ 1`. -/
def _root_.Buthe.StageTwo.Opt.OSKernel.FreqEntry.Valid (tcR : ℝ) (n : Nat) (e : OSKernel.FreqEntry) : Prop :=
  1 ≤ n ∧
  |((e.lg : ℝ) / Q96R) - Real.log n| ≤ 64 * ((n - 1 : Nat) : ℝ) / Q96R ∧
  ‖cn48Val e.rot - dirTerm tcR n‖ ≤ 850 / Q48R + 128 * (tcR + 1) * Real.sqrt n / Q96R

def _root_.Buthe.StageTwo.Opt.OSKernel.FreqTree4.EntriesValid (tcR : ℝ) (d : Nat) (t : FreqTree4) : Prop :=
  t.Full d ∧ ∀ m < 4 ^ d, ∀ e, t.get d m = some e → OSKernel.FreqEntry.Valid tcR m e

theorem _root_.Buthe.StageTwo.Opt.OSKernel.FreqTree4.entriesValid_set {tcR : ℝ} {d idx : Nat}
    {t : FreqTree4} {e : OSKernel.FreqEntry}
    (htV : t.EntriesValid tcR d) (hidx : idx < 4 ^ d) (heV : OSKernel.FreqEntry.Valid tcR idx e) :
    (t.set d idx e).EntriesValid tcR d := by
  refine ⟨FreqTree4.set_full d t idx e htV.1, fun m hm em hget => ?_⟩
  by_cases hme : m = idx
  · subst hme
    rw [FreqTree4.get_set_eq d t m e htV.1 hidx] at hget
    cases hget; exact heV
  · rw [FreqTree4.get_set_ne d t idx m e htV.1 hidx hm (Ne.symm hme)] at hget
    exact htV.2 m hm em hget

private theorem invSqrt48_spec {n : Nat} (hn : 1 ≤ n) :
    let invSq48 := Nat.div (Nat.shiftLeft 1 96) (Nat.sqrt (Nat.shiftLeft n 96))
    invSq48 ≤ Q48 ∧ |((invSq48 : ℝ) / Q48R) - 1 / Real.sqrt n| ≤ 2 / Q48R := by
  intro invSq48
  set s := Nat.sqrt (Nat.shiftLeft n 96)
  have hsGe : Q48 ≤ s := by
    have h1 : Q48 * Q48 ≤ Nat.shiftLeft n 96 := by
      rw [nat_shiftLeft_mul]
      have hq : Q48 * Q48 = 2 ^ 96 := by unfold Q48; norm_num
      rw [hq]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.le_sqrt.mpr h1
  have hsPos : 0 < s := lt_of_lt_of_le (by unfold Q48; decide) hsGe
  have hinvLe : invSq48 ≤ Q48 := by
    dsimp only [invSq48]
    have h1 : Nat.shiftLeft 1 96 = Q48 * Q48 := by rw [nat_shiftLeft_mul]; unfold Q48; norm_num
    rw [h1]
    exact (Nat.div_le_div_left hsGe (by unfold Q48; decide)).trans_eq (Nat.mul_div_cancel _ (by unfold Q48; decide))
  refine ⟨hinvLe, ?_⟩
  have hQ48sq : Q48R * Q48R = ((Nat.shiftLeft 1 96 : Nat) : ℝ) := by rw [nat_shiftLeft_mul]; unfold Q48R Q48; norm_num
  have hsRge : (1 : ℝ) ≤ (s : ℝ) / Q48R := by rw [le_div_iff₀ Q48R_pos, one_mul]; exact_mod_cast hsGe
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqGe1 : (1 : ℝ) ≤ Real.sqrt n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt this
  have hsBounds : |(s : ℝ) / Q48R - Real.sqrt n| ≤ 1 / Q48R := by
    have h96 : ((2 ^ 96 : Nat) : ℝ) = Q48R ^ 2 := by unfold Q48R Q48; norm_num
    have hle : (s : ℝ) ≤ Real.sqrt n * Q48R := by
      have hnat := Nat.sqrt_le (Nat.shiftLeft n 96)
      have hR : (s : ℝ) ^ 2 ≤ (n : ℝ) * Q48R ^ 2 := by
        have hcast : ((s * s : Nat) : ℝ) ≤ ((Nat.shiftLeft n 96 : Nat) : ℝ) := by exact_mod_cast hnat
        rw [nat_shiftLeft_mul, Nat.cast_mul, Nat.cast_mul, h96] at hcast
        nlinarith only [hcast]
      have hsq : (Real.sqrt n * Q48R) ^ 2 = (n : ℝ) * Q48R ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnPos.le]
      exact le_of_sq_le_sq (hR.trans_eq hsq.symm) (by positivity)
    have hgt : Real.sqrt n * Q48R < (s : ℝ) + 1 := by
      have hnat := Nat.lt_succ_sqrt (Nat.shiftLeft n 96)
      have hR : (n : ℝ) * Q48R ^ 2 < ((s : ℝ) + 1) ^ 2 := by
        have hcast : ((Nat.shiftLeft n 96 : Nat) : ℝ) < (((s + 1) * (s + 1) : Nat) : ℝ) := by exact_mod_cast hnat
        rw [nat_shiftLeft_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, h96] at hcast
        nlinarith only [hcast]
      have hsq : (Real.sqrt n * Q48R) ^ 2 = (n : ℝ) * Q48R ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnPos.le]
      exact lt_of_pow_lt_pow_left₀ 2 (add_nonneg (Nat.cast_nonneg s) zero_le_one) (hsq.trans_lt hR)
    rw [abs_le]
    constructor
    · have hdiv : ((s : ℝ) + 1) / Q48R = (s : ℝ) / Q48R + 1 / Q48R := add_div _ _ _
      have hgt2 : Real.sqrt n < (s : ℝ) / Q48R + 1 / Q48R := by
        rw [← hdiv, lt_div_iff₀ Q48R_pos]; exact hgt
      linarith only [hgt2]
    · have h1 : (s : ℝ) / Q48R ≤ Real.sqrt n := (div_le_iff₀ Q48R_pos).mpr hle
      have h2 : (0 : ℝ) ≤ 1 / Q48R := by positivity
      linarith only [h1, h2]
  have hdiv1 : |((invSq48 : ℝ) / Q48R) - Q48R / (s : ℝ)| ≤ 1 / Q48R := by
    have hb : |(invSq48 : ℝ) - ((Nat.shiftLeft 1 96 : Nat) : ℝ) / (s : ℝ)| ≤ 1 :=
      abs_nat_div_sub_le (Nat.shiftLeft 1 96) s hsPos
    have heq : (invSq48 : ℝ) / Q48R - Q48R / (s : ℝ) =
        ((invSq48 : ℝ) - ((Nat.shiftLeft 1 96 : Nat) : ℝ) / (s : ℝ)) / Q48R := by
      rw [← hQ48sq, sub_div, div_div, mul_div_mul_right _ _ Q48R_pos.ne']
    rw [heq, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hb Q48R_pos.le
  have hdiv2 : |Q48R / (s : ℝ) - 1 / Real.sqrt n| ≤ 1 / Q48R := by
    have hsPosR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hsPos
    have hsqPos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnPos
    have heq : Q48R / (s : ℝ) - 1 / Real.sqrt n =
        (Real.sqrt n - (s : ℝ) / Q48R) / (((s : ℝ) / Q48R) * Real.sqrt n) := by
      rw [eq_div_iff (mul_pos (div_pos hsPosR Q48R_pos) hsqPos).ne', sub_mul]
      have h1 : Q48R / (s : ℝ) * ((s : ℝ) / Q48R * Real.sqrt n) = Real.sqrt n := by
        rw [← mul_assoc, div_mul_div_comm, mul_comm (s : ℝ) Q48R, div_self (mul_ne_zero Q48R_pos.ne' hsPosR.ne'), one_mul]
      have h2 : 1 / Real.sqrt n * ((s : ℝ) / Q48R * Real.sqrt n) = (s : ℝ) / Q48R := by
        rw [mul_comm ((s : ℝ) / Q48R), ← mul_assoc, one_div_mul_cancel hsqPos.ne', one_mul]
      rw [h1, h2]
    rw [heq, abs_div, abs_of_pos (mul_pos (div_pos hsPosR Q48R_pos) hsqPos)]
    have hdenGe : (1 : ℝ) ≤ ((s : ℝ) / Q48R) * Real.sqrt n := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ ((s : ℝ) / Q48R) * Real.sqrt n := mul_le_mul hsRge hsqGe1 (by norm_num) (div_pos hsPosR Q48R_pos).le
    rw [abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hdenGe).trans hsBounds
  have htri := abs_sub_le ((invSq48 : ℝ) / Q48R) (Q48R / (s : ℝ)) (1 / Real.sqrt n)
  linarith only [htri, hdiv1, hdiv2]

theorem evalDirectRot_spec {tcNum tShift n lg96 : Nat} {tcR errLg : ℝ}
    (hn : 2 ≤ n) (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ))
    (htcLe : tcR ≤ 40000000001) (hlgLe : lg96 ≤ 16 * 2 ^ 96)
    (herrLg0 : 0 ≤ errLg) (hlg : |((lg96 : ℝ) / Q96R) - Real.log n| ≤ errLg / Q96R) :
    let invSq48 := Nat.div (Nat.shiftLeft 1 96) (Nat.sqrt (Nat.shiftLeft n 96))
    let ang96 := Nat.shiftRight (Nat.mul tcNum lg96) tShift
    ‖cn48Val (scaleCN48 (cosSinNeg48 ang96) invSq48) - dirTerm tcR n‖ ≤
      (319 / Real.sqrt n + 4) / Q48R + 1.42 * (tcR * errLg + 1) / (Real.sqrt n * Q96R) := by
  intro invSq48 ang96
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqPos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnPos
  have hsqGe1 : (1 : ℝ) ≤ Real.sqrt n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simpa using Real.sqrt_le_sqrt this
  have htc0 : 0 ≤ tcR := by rw [htcEq]; positivity
  have hangLe : ang96 ≤ 2 ^ 140 := by
    have hR : (ang96 : ℝ) ≤ ((2 ^ 140 : Nat) : ℝ) := by
      have h1 := (nat_shiftRight_bounds (tcNum * lg96) tShift).1
      have hprod : ((tcNum * lg96 : Nat) : ℝ) / ((2 ^ tShift : Nat) : ℝ) = tcR * (lg96 : ℝ) := by
        rw [htcEq, Nat.cast_mul]; ring
      rw [hprod] at h1
      have hlgR : (lg96 : ℝ) ≤ 16 * Q96R := by exact_mod_cast hlgLe
      calc (ang96 : ℝ) ≤ tcR * (lg96 : ℝ) := h1
        _ ≤ 40000000001 * (16 * Q96R) := mul_le_mul htcLe hlgR (Nat.cast_nonneg _) (by norm_num)
        _ ≤ ((2 ^ 140 : Nat) : ℝ) := by unfold Q96R; norm_num
    exact_mod_cast hR
  have hangErr : |((ang96 : ℝ) / Q96R) - tcR * Real.log n| ≤ (tcR * errLg + 1) / Q96R := by
    have h1 := abs_nat_shiftRight_sub_le (tcNum * lg96) tShift
    have hprod : ((tcNum * lg96 : Nat) : ℝ) / ((2 ^ tShift : Nat) : ℝ) / Q96R = tcR * ((lg96 : ℝ) / Q96R) := by
      rw [htcEq, Nat.cast_mul]; ring
    have hsh : |(ang96 : ℝ) / Q96R - tcR * ((lg96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
      rw [← hprod, ← sub_div, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right h1 Q96R_pos.le
    have hmul : |tcR * ((lg96 : ℝ) / Q96R) - tcR * Real.log n| ≤ tcR * errLg / Q96R := by
      rw [← mul_sub, abs_mul, abs_of_nonneg htc0, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlg htc0
    have htri := abs_sub_le ((ang96 : ℝ) / Q96R) (tcR * ((lg96 : ℝ) / Q96R)) (tcR * Real.log n)
    rw [add_div]; linarith
  have hcs := cosSinNeg48_spec hangLe
  set cs := cosSinNeg48 ang96
  have hcsB : |n48Val cs.re| ≤ 2 ∧ |n48Val cs.im| ≤ 2 := by
    have hq : (224 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (n48Val cs.re) (Real.cos (-((ang96 : ℝ) / Q96R))), Real.abs_cos_le_one (-((ang96 : ℝ) / Q96R)), hcs.1],
           by linarith [abs_sub_abs_le_abs_sub (n48Val cs.im) (Real.sin (-((ang96 : ℝ) / Q96R))), Real.abs_sin_le_one (-((ang96 : ℝ) / Q96R)), hcs.2]⟩
  have ⟨hinvLe, hinvErr⟩ := invSqrt48_spec (by omega : 1 ≤ n)
  have hsc := scaleCN48_approx hcsB hinvLe
  have hscNorm : ‖cn48Val (scaleCN48 cs invSq48) - (((invSq48 : ℝ) / Q48R : ℝ) : ℂ) * cn48Val cs‖ ≤ 1.42 / Q48R := by
    refine (complex_norm_le_sqrt2_of_coords (ε := 1 / Q48R) (by positivity) ?_ ?_).trans_eq (mul_one_div 1.42 Q48R)
    · rw [Complex.sub_re, cn48Val_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cn48Val_re, mul_comm]
      exact hsc.1
    · rw [Complex.sub_im, cn48Val_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, cn48Val_im, mul_comm]
      exact hsc.2
  have hcsNorm : ‖cn48Val cs - expI (-tcR * Real.log n)‖ ≤
      1.42 * (224 / Q48R) + (tcR * errLg + 1) / Q96R := by
    have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hcs.1 hcs.2
    have h2 : ‖expI (-((ang96 : ℝ) / Q96R)) - expI (-tcR * Real.log n)‖ ≤ (tcR * errLg + 1) / Q96R := by
      refine (norm_expI_sub_expI_le _ _).trans ?_
      rw [show -((ang96 : ℝ) / Q96R) - -tcR * Real.log n = -(((ang96 : ℝ) / Q96R) - tcR * Real.log n) by ring, abs_neg]
      exact hangErr
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val cs) (expI (-((ang96 : ℝ) / Q96R))) (expI (-tcR * Real.log n))
    linarith
  have hinvLeSqrt : (invSq48 : ℝ) / Q48R ≤ 1 / Real.sqrt n + 2 / Q48R := by linarith [(abs_le.mp hinvErr).2]
  have hinvPos : 0 ≤ (invSq48 : ℝ) / Q48R := by positivity
  have hnormCs : ‖cn48Val cs‖ ≤ 1 + 1.42 * (224 / Q48R) := by
    have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hcs.1 hcs.2
    have := norm_sub_norm_le (cn48Val cs) (expI (-((ang96 : ℝ) / Q96R)))
    rw [norm_expI] at this; linarith
  have hq320 : 1.42 * (224 / Q48R) ≤ 319 / Q48R := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
  have hprod : ‖(((invSq48 : ℝ) / Q48R : ℝ) : ℂ) * cn48Val cs - dirTerm tcR n‖ ≤
      (319 / Real.sqrt n + 2.5) / Q48R + 1.42 * (tcR * errLg + 1) / (Real.sqrt n * Q96R) := by
    unfold dirTerm
    have hsp : (((invSq48 : ℝ) / Q48R : ℝ) : ℂ) * cn48Val cs - ((1 / Real.sqrt n : ℝ) : ℂ) * expI (-tcR * Real.log n) =
        (((invSq48 : ℝ) / Q48R - 1 / Real.sqrt n : ℝ) : ℂ) * cn48Val cs +
        ((1 / Real.sqrt n : ℝ) : ℂ) * (cn48Val cs - expI (-tcR * Real.log n)) := by push_cast; ring
    rw [hsp]
    have hA : ‖(((invSq48 : ℝ) / Q48R - 1 / Real.sqrt n : ℝ) : ℂ) * cn48Val cs‖ ≤ 2.5 / Q48R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcs12 : ‖cn48Val cs‖ ≤ 1.25 := by
        have : (319 : ℝ) / Q48R ≤ 0.25 := by unfold Q48R Q48; norm_num
        linarith
      calc _ ≤ (2 / Q48R) * 1.25 := mul_le_mul hinvErr hcs12 (norm_nonneg _) (by positivity)
        _ = 2.5 / Q48R := by ring
    have hB : ‖((1 / Real.sqrt n : ℝ) : ℂ) * (cn48Val cs - expI (-tcR * Real.log n))‖ ≤
        (319 / Real.sqrt n) / Q48R + 1.42 * (tcR * errLg + 1) / (Real.sqrt n * Q96R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc _ ≤ (1 / Real.sqrt n) * (319 / Q48R + (tcR * errLg + 1) / Q96R) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (319 / Real.sqrt n) / Q48R + (tcR * errLg + 1) / (Real.sqrt n * Q96R) := by ring
        _ ≤ (319 / Real.sqrt n) / Q48R + 1.42 * (tcR * errLg + 1) / (Real.sqrt n * Q96R) := by
            refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
            have : 0 ≤ tcR * errLg + 1 := by positivity
            linarith
    have htri := norm_add_le
      ((((invSq48 : ℝ) / Q48R - 1 / Real.sqrt n : ℝ) : ℂ) * cn48Val cs)
      (((1 / Real.sqrt n : ℝ) : ℂ) * (cn48Val cs - expI (-tcR * Real.log n)))
    rw [add_div]; linarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (scaleCN48 cs invSq48))
    ((((invSq48 : ℝ) / Q48R : ℝ) : ℂ) * cn48Val cs) (dirTerm tcR n)
  have hsum : (319 / Real.sqrt n + 2.5) / Q48R + 1.42 / Q48R ≤ (319 / Real.sqrt n + 4) / Q48R := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
  linarith

/-- Helper: composite step `n = p * m` (`2 ≤ p ≤ 31`) is strictly contractive (`1/√2 < 0.708`)! -/
private theorem freqEntry_mul_step {tcR : ℝ} {p m lgP : Nat} {rp : CN48} {em : OSKernel.FreqEntry}
    (hp : 2 ≤ p) (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001) (hmLe : m ≤ 80000)
    (hlgP : |((lgP : ℝ) / Q96R) - Real.log p| ≤ 1 / Q96R)
    (hrp : ‖cn48Val rp - dirTerm tcR p‖ ≤ 230 / Q48R + 2 * (tcR + 1) / Q96R)
    (hem : OSKernel.FreqEntry.Valid tcR m em) :
    OSKernel.FreqEntry.Valid tcR (p * m) ⟨Nat.add em.lg lgP, CN48.mul rp em.rot⟩ := by
  obtain ⟨hm1, hlgM, hrotM⟩ := hem
  have hpm1 : 1 ≤ p * m := Nat.mul_pos (by omega) hm1
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨hpm1, ?_, ?_⟩
  · have hcast : ((Nat.add em.lg lgP : Nat) : ℝ) / Q96R - Real.log ((p * m : Nat) : ℝ) =
        ((em.lg : ℝ) / Q96R - Real.log m) + ((lgP : ℝ) / Q96R - Real.log p) := by
      change ((em.lg + lgP : Nat) : ℝ) / Q96R - _ = _
      rw [Nat.cast_add, add_div, Nat.cast_mul, Real.log_mul hpPos.ne' hmPos.ne']; ring
    rw [hcast]
    have htri := abs_add_le ((em.lg : ℝ) / Q96R - Real.log m) ((lgP : ℝ) / Q96R - Real.log p)
    have hnat : 64 * (m - 1) + 1 ≤ 64 * (p * m - 1) := by
      have : m + 1 ≤ p * m := by nlinarith only [hp, hm1]
      omega
    have hR : (64 * ((m - 1 : Nat) : ℝ) + 1) / Q96R ≤ 64 * ((p * m - 1 : Nat) : ℝ) / Q96R := by
      refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
      exact_mod_cast hnat
    rw [add_div] at hR; linarith
  · have hsqrt2 : (1.414 : ℝ) ≤ Real.sqrt 2 := by
      have : (1.414 : ℝ) ^ 2 ≤ 2 := by norm_num
      exact Real.le_sqrt_of_sq_le this
    have hsqrtP : Real.sqrt 2 ≤ Real.sqrt p := Real.sqrt_le_sqrt (by exact_mod_cast hp)
    have hinvSqrtP : 1 / Real.sqrt p ≤ 0.7073 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hpPos)]
      linarith
    have hinvSqrtM : 1 / Real.sqrt m ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hmPos)]
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm1)
    have hsmall : 850 / Q48R + 128 * (tcR + 1) * Real.sqrt m / Q96R ≤ 1 / 100000 := by
      have hsqM : Real.sqrt m ≤ 300 := by
        have hmR : (m : ℝ) ≤ 80000 := by exact_mod_cast hmLe
        have : (m : ℝ) ≤ 300 ^ 2 := by linarith
        exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
      have h1 : 128 * (tcR + 1) * Real.sqrt m / Q96R ≤ 128 * 40000000002 * 300 / Q96R := by
        refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
        have := mul_le_mul (by linarith : tcR + 1 ≤ 40000000002) hsqM (Real.sqrt_nonneg _) (by norm_num)
        linarith
      have h2 : 850 / Q48R + 128 * 40000000002 * 300 / Q96R ≤ 1 / 100000 := by
        unfold Q48R Q48 Q96R; norm_num
      linarith
    have hrpSmall : 230 / Q48R + 2 * (tcR + 1) / Q96R ≤ 1 / 100000 := by
      have h1 : 2 * (tcR + 1) / Q96R ≤ 2 * 40000000002 / Q96R :=
        div_le_div_of_nonneg_right (by linarith) Q96R_pos.le
      have h2 : 230 / Q48R + 2 * 40000000002 / Q96R ≤ 1 / 100000 := by unfold Q48R Q48 Q96R; norm_num
      linarith
    have hnormRp : ‖cn48Val rp‖ ≤ 0.708 := by
      have := norm_sub_norm_le (cn48Val rp) (dirTerm tcR p)
      rw [norm_dirTerm tcR (by omega)] at this; linarith
    have hnormEm : ‖cn48Val em.rot‖ ≤ 2 := by
      have := norm_sub_norm_le (cn48Val em.rot) (dirTerm tcR m)
      rw [norm_dirTerm tcR hm1] at this; linarith
    have hmul := norm_CN48_mul_sub_le (a := rp) (b := em.rot)
      ⟨(Complex.abs_re_le_norm (cn48Val rp)).trans (by linarith only [hnormRp]),
       (Complex.abs_im_le_norm (cn48Val rp)).trans (by linarith only [hnormRp])⟩
      ⟨(Complex.abs_re_le_norm (cn48Val em.rot)).trans (by linarith only [hnormEm]),
       (Complex.abs_im_le_norm (cn48Val em.rot)).trans (by linarith only [hnormEm])⟩
    have hsp : cn48Val rp * cn48Val em.rot - dirTerm tcR (p * m) =
        cn48Val rp * (cn48Val em.rot - dirTerm tcR m) + (cn48Val rp - dirTerm tcR p) * dirTerm tcR m := by
      rw [dirTerm_mul tcR (by omega) hm1]; ring
    have hA : ‖cn48Val rp * (cn48Val em.rot - dirTerm tcR m)‖ ≤
        0.708 * (850 / Q48R + 128 * (tcR + 1) * Real.sqrt m / Q96R) := by
      rw [norm_mul]
      exact mul_le_mul hnormRp hrotM (norm_nonneg _) (by norm_num)
    have hB : ‖(cn48Val rp - dirTerm tcR p) * dirTerm tcR m‖ ≤
        (230 / Q48R + 2 * (tcR + 1) / Q96R) * 1 := by
      rw [norm_mul, norm_dirTerm tcR hm1]
      exact mul_le_mul hrp hinvSqrtM (by positivity) (by positivity)
    have hsqProd : Real.sqrt ((p * m : Nat) : ℝ) = Real.sqrt p * Real.sqrt m := by
      rw [Nat.cast_mul, Real.sqrt_mul hpPos.le]
    have hsqPM : 1.414 * Real.sqrt m ≤ Real.sqrt ((p * m : Nat) : ℝ) := by
      rw [hsqProd]; exact mul_le_mul_of_nonneg_right (hsqrt2.trans hsqrtP) (Real.sqrt_nonneg _)
    have hsqMge1 : (1 : ℝ) ≤ Real.sqrt m := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm1)
    have htcBound : 0.708 * (128 * (tcR + 1) * Real.sqrt m / Q96R) + 2 * (tcR + 1) / Q96R ≤
        128 * (tcR + 1) * Real.sqrt ((p * m : Nat) : ℝ) / Q96R := by
      have h1 : 0.708 * (128 * (tcR + 1) * Real.sqrt m) + 2 * (tcR + 1) ≤
          128 * (tcR + 1) * (1.414 * Real.sqrt m) := by
        have hpos : 0 ≤ tcR + 1 := by linarith
        nlinarith only [hpos, hsqMge1]
      have h2 : 128 * (tcR + 1) * (1.414 * Real.sqrt m) ≤ 128 * (tcR + 1) * Real.sqrt ((p * m : Nat) : ℝ) :=
        mul_le_mul_of_nonneg_left hsqPM (by linarith)
      have h3 := div_le_div_of_nonneg_right (h1.trans h2) Q96R_pos.le
      have hrew : (0.708 * (128 * (tcR + 1) * Real.sqrt m) + 2 * (tcR + 1)) / Q96R =
          0.708 * (128 * (tcR + 1) * Real.sqrt m / Q96R) + 2 * (tcR + 1) / Q96R := by ring
      linarith
    have h48Bound : 4 / Q48R + 0.708 * (850 / Q48R) + 230 / Q48R ≤ 850 / Q48R := by
      have : 4 / Q48R + 0.708 * (850 / Q48R) + 230 / Q48R = 835.8 / Q48R := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    have hAB : ‖cn48Val rp * cn48Val em.rot - dirTerm tcR (p * m)‖ ≤
        0.708 * (850 / Q48R + 128 * (tcR + 1) * Real.sqrt m / Q96R) + (230 / Q48R + 2 * (tcR + 1) / Q96R) * 1 := by
      rw [hsp]; exact (norm_add_le _ _).trans (add_le_add hA hB)
    have htri := (norm_sub_le_norm_sub_add_norm_sub (cn48Val (CN48.mul rp em.rot))
      (cn48Val rp * cn48Val em.rot) (dirTerm tcR (p * m))).trans (add_le_add hmul hAB)
    linarith

theorem nextFreqEntry_spec {tcNum tShift d n prevLg : Nat} {tcR : ℝ}
    {t : FreqTree4} {e : OSKernel.FreqEntry}
    (hn : 1 ≤ n) (hnLe : n ≤ 80000) (hnHalf : n / 2 < 4 ^ d)
    (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ))
    (htcLe : tcR ≤ 40000000001)
    (htV : t.EntriesValid tcR d)
    (hprev : 2 ≤ n → |((prevLg : ℝ) / Q96R) - Real.log ((n - 1 : Nat) : ℝ)| ≤ 64 * ((n - 2 : Nat) : ℝ) / Q96R)
    (h : nextFreqEntry tcNum tShift d (buildSmallPrimes tcNum tShift) t n prevLg = some e) :
    OSKernel.FreqEntry.Valid tcR n e := by
  have htc0 : 0 ≤ tcR := by rw [htcEq]; positivity
  have hsp : ∀ (p lgP : Nat), 2 ≤ p → p ≤ 31 → |((lgP : ℝ) / Q96R) - Real.log p| ≤ 1 / Q96R →
      ‖cn48Val (makePrimeRot tcNum tShift p lgP) - dirTerm tcR p‖ ≤ 230 / Q48R + 2 * (tcR + 1) / Q96R := by
    intro p lgP hp2 hp31 hlgP
    have hlgLe : lgP ≤ 16 * 2 ^ 96 := by
      have hlog31 : Real.log (p : ℝ) ≤ 4 := by
        have h1 : (p : ℝ) ≤ Real.exp 4 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
            rw [show (4 : ℝ) = (4 : Nat) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) he 4
          have hpR : (p : ℝ) ≤ 31 := by exact_mod_cast hp31
          norm_num at h4; linarith
        exact (Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) h1).trans (by rw [Real.log_exp])
      have hR : (lgP : ℝ) ≤ 16 * Q96R := by
        have hq : (1 : ℝ) / Q96R ≤ 1 := by unfold Q96R; norm_num
        have h1 : (lgP : ℝ) / Q96R ≤ 16 := by linarith [(abs_le.mp hlgP).2]
        exact (div_le_iff₀ Q96R_pos).mp h1
      exact_mod_cast hR
    have hdir := evalDirectRot_spec hp2 htcEq htcLe hlgLe (by norm_num) hlgP
    have hsqrt2 : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hsqrtP : Real.sqrt 2 ≤ Real.sqrt p := Real.sqrt_le_sqrt (by exact_mod_cast hp2)
    have hsqPos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
    have h1 : (319 / Real.sqrt p + 4) / Q48R ≤ 230 / Q48R := by
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      have : 319 / Real.sqrt p ≤ 226 := by rw [div_le_iff₀ hsqPos]; linarith
      linarith
    have h2 : 1.42 * (tcR * 1 + 1) / (Real.sqrt p * Q96R) ≤ 2 * (tcR + 1) / Q96R := by
      rw [div_le_div_iff₀ (mul_pos hsqPos Q96R_pos) Q96R_pos]
      have hpos : 0 ≤ (tcR + 1) * Q96R := by positivity
      have h3 : 1.42 * (tcR * 1 + 1) * Q96R ≤ 2 * (tcR + 1) * (1.414 * Q96R) := by
        calc 1.42 * (tcR * 1 + 1) * Q96R = 1.42 * ((tcR + 1) * Q96R) := by ring
          _ ≤ 2.828 * ((tcR + 1) * Q96R) := mul_le_mul_of_nonneg_right (by norm_num) hpos
          _ = 2 * (tcR + 1) * (1.414 * Q96R) := by ring
      have h4 : 2 * (tcR + 1) * (1.414 * Q96R) ≤ 2 * (tcR + 1) * (Real.sqrt p * Q96R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsqrt2.trans hsqrtP) Q96R_pos.le) (by linarith)
      linarith
    exact hdir.trans (add_le_add h1 h2)
  have hvc := verifiedQ96Consts
  have hcomp : ∀ (p lgP : Nat) (rp : CN48), 2 ≤ p → p ≤ 31 → n % p = 0 →
      |((lgP : ℝ) / Q96R) - Real.log p| ≤ 1 / Q96R →
      ‖cn48Val rp - dirTerm tcR p‖ ≤ 230 / Q48R + 2 * (tcR + 1) / Q96R →
      (match t.get d (Nat.div n p) with
       | some em => some ⟨Nat.add em.lg lgP, CN48.mul rp em.rot⟩
       | none => none) = some e →
      OSKernel.FreqEntry.Valid tcR n e := by
    intro p lgP rp hp2 hp31 hmod hlgP hrp hm
    cases hg : t.get d (Nat.div n p) with
    | none => simp [hg] at hm
    | some em =>
      simp only [hg, Option.some.injEq] at hm
      subst e
      have hpm : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hdivLe : n / p ≤ 80000 := (Nat.div_le_self n p).trans hnLe
      have hdivLt : n / p < 4 ^ d := lt_of_le_of_lt (Nat.div_le_div_left hp2 (by decide)) hnHalf
      have hv := freqEntry_mul_step hp2 htc0 htcLe hdivLe hlgP hrp (htV.2 _ hdivLt _ hg)
      rwa [hpm] at hv
  unfold nextFreqEntry at h
  by_cases h1 : Nat.beq n 1 = true
  · rw [if_pos h1] at h; simp only [Option.some.injEq] at h; subst e
    have hn1 : n = 1 := Nat.eq_of_beq_eq_true h1; subst hn1
    refine ⟨le_rfl, by simp, ?_⟩
    rw [cn48Val_one, dirTerm_one, sub_self, norm_zero]; positivity
  rw [if_neg h1] at h
  by_cases h2 : Nat.beq (Nat.land n 1) 0 = true
  · rw [if_pos h2] at h
    have hmod : n % 2 = 0 := by have := Nat.eq_of_beq_eq_true h2; rw [show Nat.land n 1 = n % 2 by simpa using nat_land_mask n 1] at this; exact this
    have hsh : Nat.shiftRight n 1 = Nat.div n 2 := by rw [nat_shiftRight_div]; rfl
    rw [hsh] at h
    exact hcomp 2 log2_96 _ (by decide) (by decide) hmod hvc.log2 (hsp 2 log2_96 (by decide) (by decide) hvc.log2) h
  rw [if_neg h2] at h
  by_cases h3 : Nat.beq (Nat.mod n 3) 0 = true
  · rw [if_pos h3] at h
    exact hcomp 3 log3_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h3) hvc.log3 (hsp 3 log3_96 (by decide) (by decide) hvc.log3) h
  rw [if_neg h3] at h
  by_cases h5 : Nat.beq (Nat.mod n 5) 0 = true
  · rw [if_pos h5] at h
    exact hcomp 5 log5_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h5) hvc.log5 (hsp 5 log5_96 (by decide) (by decide) hvc.log5) h
  rw [if_neg h5] at h
  by_cases h7 : Nat.beq (Nat.mod n 7) 0 = true
  · rw [if_pos h7] at h
    exact hcomp 7 log7_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h7) hvc.log7 (hsp 7 log7_96 (by decide) (by decide) hvc.log7) h
  rw [if_neg h7] at h
  by_cases h11 : Nat.beq (Nat.mod n 11) 0 = true
  · rw [if_pos h11] at h
    exact hcomp 11 log11_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h11) hvc.log11 (hsp 11 log11_96 (by decide) (by decide) hvc.log11) h
  rw [if_neg h11] at h
  by_cases h13 : Nat.beq (Nat.mod n 13) 0 = true
  · rw [if_pos h13] at h
    exact hcomp 13 log13_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h13) hvc.log13 (hsp 13 log13_96 (by decide) (by decide) hvc.log13) h
  rw [if_neg h13] at h
  by_cases h17 : Nat.beq (Nat.mod n 17) 0 = true
  · rw [if_pos h17] at h
    exact hcomp 17 log17_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h17) hvc.log17 (hsp 17 log17_96 (by decide) (by decide) hvc.log17) h
  rw [if_neg h17] at h
  by_cases h19 : Nat.beq (Nat.mod n 19) 0 = true
  · rw [if_pos h19] at h
    exact hcomp 19 log19_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h19) hvc.log19 (hsp 19 log19_96 (by decide) (by decide) hvc.log19) h
  rw [if_neg h19] at h
  by_cases h23 : Nat.beq (Nat.mod n 23) 0 = true
  · rw [if_pos h23] at h
    exact hcomp 23 log23_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h23) hvc.log23 (hsp 23 log23_96 (by decide) (by decide) hvc.log23) h
  rw [if_neg h23] at h
  by_cases h29 : Nat.beq (Nat.mod n 29) 0 = true
  · rw [if_pos h29] at h
    exact hcomp 29 log29_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h29) hvc.log29 (hsp 29 log29_96 (by decide) (by decide) hvc.log29) h
  rw [if_neg h29] at h
  by_cases h31 : Nat.beq (Nat.mod n 31) 0 = true
  · rw [if_pos h31] at h
    exact hcomp 31 log31_96 _ (by decide) (by decide) (Nat.eq_of_beq_eq_true h31) hvc.log31 (hsp 31 log31_96 (by decide) (by decide) hvc.log31) h
  · rw [if_neg h31] at h
    -- Large prime (or product of primes `≥ 37`): `n ≥ 37`!
    simp only [Option.some.injEq] at h; subst e
    have hnGe37 : 37 ≤ n := by
      have hne1 : n ≠ 1 := fun hc => h1 (Nat.beq_eq.mpr hc)
      have hn2 : n % 2 ≠ 0 := fun hc => h2 (by rw [show Nat.land n 1 = n % 2 by simpa using nat_land_mask n 1]; exact Nat.beq_eq.mpr hc)
      have hn3 : n % 3 ≠ 0 := fun hc => h3 (Nat.beq_eq.mpr hc)
      have hn5 : n % 5 ≠ 0 := fun hc => h5 (Nat.beq_eq.mpr hc)
      have hn7 : n % 7 ≠ 0 := fun hc => h7 (Nat.beq_eq.mpr hc)
      have hn11 : n % 11 ≠ 0 := fun hc => h11 (Nat.beq_eq.mpr hc)
      have hn13 : n % 13 ≠ 0 := fun hc => h13 (Nat.beq_eq.mpr hc)
      have hn17 : n % 17 ≠ 0 := fun hc => h17 (Nat.beq_eq.mpr hc)
      have hn19 : n % 19 ≠ 0 := fun hc => h19 (Nat.beq_eq.mpr hc)
      have hn23 : n % 23 ≠ 0 := fun hc => h23 (Nat.beq_eq.mpr hc)
      have hn29 : n % 29 ≠ 0 := fun hc => h29 (Nat.beq_eq.mpr hc)
      have hn31 : n % 31 ≠ 0 := fun hc => h31 (Nat.beq_eq.mpr hc)
      have hsmall37 : ∀ k < 37, k = 0 ∨ k = 1 ∨ k % 2 = 0 ∨ k % 3 = 0 ∨ k % 5 = 0 ∨ k % 7 = 0 ∨
          k % 11 = 0 ∨ k % 13 = 0 ∨ k % 17 = 0 ∨ k % 19 = 0 ∨ k % 23 = 0 ∨ k % 29 = 0 ∨ k % 31 = 0 := by decide
      by_contra hlt; push_neg at hlt
      rcases hsmall37 n hlt with h0 | h1' | h2' | h3' | h5' | h7' | h11' | h13' | h17' | h19' | h23' | h29' | h31'
      · omega
      · exact hne1 h1'
      · exact hn2 h2'
      · exact hn3 h3'
      · exact hn5 h5'
      · exact hn7 h7'
      · exact hn11 h11'
      · exact hn13 h13'
      · exact hn17 h17'
      · exact hn19 h19'
      · exact hn23 h23'
      · exact hn29 h29'
      · exact hn31 h31'
    have hm32 : 32 ≤ Nat.sub n 1 := by rw [nat_sub_eq]; omega
    have hstep := log1pInv96_spec hm32
    rw [nat_sub_eq] at hstep
    have hpr := hprev (by omega)
    have hlogId : Real.log ((n - 1 : Nat) : ℝ) + Real.log (1 + 1 / ((n - 1 : Nat) : ℝ)) = Real.log (n : ℝ) := by
      have hmPos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have h1p : 1 + 1 / ((n - 1 : Nat) : ℝ) = (n : ℝ) / ((n - 1 : Nat) : ℝ) := by
        have hnGt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
        have hmPos' : (n : ℝ) - 1 ≠ 0 := by linarith
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hmPos']; ring
      rw [h1p, Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) hmPos.ne']; ring
    set lg := Nat.add prevLg (log1pInv96 (Nat.sub n 1))
    have hlgErr : |((lg : ℝ) / Q96R) - Real.log n| ≤ 64 * ((n - 1 : Nat) : ℝ) / Q96R := by
      have hcast : ((lg : ℝ) / Q96R) - Real.log n =
          ((prevLg : ℝ) / Q96R - Real.log ((n - 1 : Nat) : ℝ)) +
          ((log1pInv96 (n - 1) : ℝ) / Q96R - Real.log (1 + 1 / ((n - 1 : Nat) : ℝ))) := by
        dsimp only [lg]; rw [nat_add_eq, nat_sub_eq, Nat.cast_add, add_div, ← hlogId]; ring
      rw [hcast]
      have htri := abs_add_le ((prevLg : ℝ) / Q96R - Real.log ((n - 1 : Nat) : ℝ))
        ((log1pInv96 (n - 1) : ℝ) / Q96R - Real.log (1 + 1 / ((n - 1 : Nat) : ℝ)))
      have hnat : 64 * ((n - 2 : Nat) : ℝ) + 64 = 64 * ((n - 1 : Nat) : ℝ) := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this]; push_cast; ring
      have hsumEq : (64 * ((n - 2 : Nat) : ℝ)) / Q96R + 64 / Q96R = 64 * ((n - 1 : Nat) : ℝ) / Q96R := by
        rw [← add_div, hnat]
      linarith only [htri, hpr, hstep, hsumEq]
    have hlgLe : lg ≤ 16 * 2 ^ 96 := by
      have hlogN : Real.log (n : ℝ) ≤ 12 := by
        have h1 : (n : ℝ) ≤ Real.exp 12 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h12 : (2.7 : ℝ) ^ 12 ≤ Real.exp 12 := by
            rw [show (12 : ℝ) = (12 : Nat) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) he 12
          have hnR : (n : ℝ) ≤ 80000 := by exact_mod_cast hnLe
          norm_num at h12; linarith
        exact (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) h1).trans (by rw [Real.log_exp])
      have hR : (lg : ℝ) ≤ 16 * Q96R := by
        have hq : 64 * ((n - 1 : Nat) : ℝ) / Q96R ≤ 1 := by
          have : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by omega)
          have h1 : 64 * ((n - 1 : Nat) : ℝ) ≤ 64 * 80000 := by linarith
          calc _ ≤ (64 * 80000 : ℝ) / Q96R := div_le_div_of_nonneg_right h1 Q96R_pos.le
            _ ≤ 1 := by unfold Q96R; norm_num
        have h1 : (lg : ℝ) / Q96R ≤ 16 := by linarith [(abs_le.mp hlgErr).2]
        exact (div_le_iff₀ Q96R_pos).mp h1
      exact_mod_cast hR
    have hdir := evalDirectRot_spec (by omega : 2 ≤ n) htcEq htcLe hlgLe (by positivity) hlgErr
    refine ⟨hn, hlgErr, hdir.trans ?_⟩
    have hsqPos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hsqGe6 : (6 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 36 ≤ n by omega))
    have hA : (319 / Real.sqrt n + 4) / Q48R ≤ 850 / Q48R := by
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      have : 319 / Real.sqrt n ≤ 60 := by rw [div_le_iff₀ hsqPos]; linarith
      linarith
    have hB : 1.42 * (tcR * (64 * ((n - 1 : Nat) : ℝ)) + 1) / (Real.sqrt n * Q96R) ≤
        128 * (tcR + 1) * Real.sqrt n / Q96R := by
      rw [div_le_div_iff₀ (mul_pos hsqPos Q96R_pos) Q96R_pos]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      have hn1 : ((n - 1 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have h1 : 1.42 * (tcR * (64 * ((n - 1 : Nat) : ℝ)) + 1) ≤ 128 * (tcR + 1) * (n : ℝ) := by
        have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [htc0, hn1, hnGe1]
      have h2 : 128 * (tcR + 1) * Real.sqrt n * (Real.sqrt n * Q96R) = 128 * (tcR + 1) * (n : ℝ) * Q96R := by
        calc _ = 128 * (tcR + 1) * (Real.sqrt n * Real.sqrt n) * Q96R := by ring
          _ = 128 * (tcR + 1) * (n : ℝ) * Q96R := by rw [hsq]
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 Q96R_pos.le
    exact add_le_add hA hB

/-! ### 3b. `BinAcc8`, `PackBundle`, `sieveBinPackAux`, `finalizeOrder`, `extractCombineOrders` -/

def _root_.Buthe.StageTwo.Opt.OSKernel.BinAcc8.getR (b : BinAcc8) : Nat → CN48
  | 0 => ⟨b.r0, b.i0⟩
  | 1 => ⟨b.r1, b.i1⟩
  | 2 => ⟨b.r2, b.i2⟩
  | 3 => ⟨b.r3, b.i3⟩
  | 4 => ⟨b.r4, b.i4⟩
  | 5 => ⟨b.r5, b.i5⟩
  | 6 => ⟨b.r6, b.i6⟩
  | 7 => ⟨b.r7, b.i7⟩
  | _ => CN48.zero

def _root_.Buthe.StageTwo.Opt.OSKernel.PackBundle.getSt (pb : PackBundle) : Nat → OrderPackState
  | 0 => pb.st0
  | 1 => pb.st1
  | 2 => pb.st2
  | 3 => pb.st3
  | 4 => pb.st4
  | 5 => pb.st5
  | 6 => pb.st6
  | 7 => pb.st7
  | _ => OrderPackState.empty

theorem BinAcc8.getR_zero (r : Nat) : BinAcc8.zero.getR r = CN48.zero := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

/-- Exact complex target summed in bin `k` for Taylor order `r`. -/
noncomputable def binTarget (tcR halfDuR ukR : ℝ) (ns : Finset Nat) (r : Nat) : ℂ :=
  ∑ n ∈ ns, dirTerm tcR n * (((Real.log n - ukR) / halfDuR : ℝ) : ℂ) ^ r

noncomputable def binSieveErr (tcR : ℝ) (ns : Finset Nat) : ℝ :=
  ∑ n ∈ ns, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R)

def _root_.Buthe.StageTwo.Opt.OSKernel.BinAcc8.Good (tcR halfDuR ukR : ℝ) (R : Nat) (ns : Finset Nat) (b : BinAcc8) : Prop :=
  (∀ n ∈ ns, 1 ≤ n ∧ |(Real.log n - ukR) / halfDuR| ≤ 1.002) ∧
  (∑ n ∈ ns, (1 : ℝ) / Real.sqrt n ≤ 570) ∧
  (∀ r < R, ‖cn48Val (b.getR r) - binTarget tcR halfDuR ukR ns r‖ ≤ binSieveErr tcR ns)

private theorem binTarget_norm_le {tcR halfDuR ukR : ℝ} {ns : Finset Nat} {r : Nat}
    (hr : r ≤ 7) (hns : ∀ n ∈ ns, 1 ≤ n ∧ |(Real.log n - ukR) / halfDuR| ≤ 1.002)
    (hsum : ∑ n ∈ ns, (1 : ℝ) / Real.sqrt n ≤ 570) :
    ‖binTarget tcR halfDuR ukR ns r‖ ≤ 580 := by
  unfold binTarget
  calc ‖∑ n ∈ ns, dirTerm tcR n * (((Real.log n - ukR) / halfDuR : ℝ) : ℂ) ^ r‖
      ≤ ∑ n ∈ ns, ‖dirTerm tcR n * (((Real.log n - ukR) / halfDuR : ℝ) : ℂ) ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ ns, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hx⟩ := hns n hn
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_dirTerm tcR hn1]
        have hpow : |(Real.log n - ukR) / halfDuR| ^ r ≤ (1.002 : ℝ) ^ 7 :=
          (pow_le_pow_left₀ (abs_nonneg _) hx r).trans (pow_le_pow_right₀ (by norm_num) hr)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (∑ n ∈ ns, (1 : ℝ) / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by rw [Finset.sum_mul]
    _ ≤ 570 * (1.002 : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ 580 := by norm_num

theorem binAcc8_norm_le {tcR halfDuR ukR : ℝ} {R : Nat} {ns : Finset Nat} {b : BinAcc8}
    (hR : R ≤ 8) (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001) (hnsLe : ∀ n ∈ ns, n ≤ 80000)
    (hcard : ns.card ≤ 80000) (hb : b.Good tcR halfDuR ukR R ns) {r : Nat} (hr : r < R) :
    |n48Val (b.getR r).re| ≤ 600 ∧ |n48Val (b.getR r).im| ≤ 600 := by
  have htar := binTarget_norm_le (tcR := tcR) (by omega : r ≤ 7) hb.1 hb.2.1
  have herr : binSieveErr tcR ns ≤ 1 := by
    unfold binSieveErr
    calc ∑ n ∈ ns, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R)
        ≤ ∑ _n ∈ ns, (920 / Q48R + 130 * 40000000002 * 300 / Q96R) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hsq : Real.sqrt n ≤ 300 := by
            have hnR : (n : ℝ) ≤ 80000 := by exact_mod_cast hnsLe n hn
            have : (n : ℝ) ≤ 300 ^ 2 := by linarith
            exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
          have h1 : 130 * (tcR + 1) * Real.sqrt n ≤ 130 * 40000000002 * 300 := by
            have := mul_le_mul (by linarith : tcR + 1 ≤ 40000000002) hsq (Real.sqrt_nonneg _) (by norm_num)
            linarith
          exact add_le_add le_rfl (div_le_div_of_nonneg_right h1 Q96R_pos.le)
      _ = (ns.card : ℝ) * (920 / Q48R + 130 * 40000000002 * 300 / Q96R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 80000 * (920 / Q48R + 130 * 40000000002 * 300 / Q96R) := by
          have hcardR : (ns.card : ℝ) ≤ 80000 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ ≤ 1 := by unfold Q48R Q48 Q96R; norm_num
  have hnorm : ‖cn48Val (b.getR r)‖ ≤ 581 := by
    have := norm_sub_norm_le (cn48Val (b.getR r)) (binTarget tcR halfDuR ukR ns r)
    linarith [hb.2.2 r hr]
  exact ⟨(Complex.abs_re_le_norm (cn48Val (b.getR r))).trans (by linarith),
         (Complex.abs_im_le_norm (cn48Val (b.getR r))).trans (by linarith)⟩

private theorem addTerm_step_pow {a : CN48} {x48 : Nat} {xR tcR : ℝ} {n r : Nat}
    (hn : 1 ≤ n) (hnLe : n ≤ 80000) (hr : r ≤ 6)
    (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001)
    (hxB : |xR| ≤ 1.001) (hxErr : |n48Val x48 - xR| ≤ 5.05 / Q48R)
    (ha : ‖cn48Val a - dirTerm tcR n * (xR : ℂ) ^ r‖ ≤
      (850 + 8 * (r : ℝ)) / Q48R + (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R) :
    let a' : CN48 := ⟨n48Mul a.re x48, n48Mul a.im x48⟩
    ‖cn48Val a' - dirTerm tcR n * (xR : ℂ) ^ (r + 1)‖ ≤
      (850 + 8 * ((r + 1 : Nat) : ℝ)) / Q48R + (128 + 0.2 * ((r + 1 : Nat) : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
  intro a'
  have hrR : (r : ℝ) ≤ 6 := by exact_mod_cast hr
  have hqSmall : (850 + 8 * (r : ℝ)) / Q48R + (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R ≤ 1 / 100000 := by
    have hsq : Real.sqrt n ≤ 300 := by
      have hnR : (n : ℝ) ≤ 80000 := by exact_mod_cast hnLe
      have : (n : ℝ) ≤ 300 ^ 2 := by linarith
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
    have h1 : (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n ≤ 130 * 40000000002 * 300 := by
      have h1a : (128 + 0.2 * (r : ℝ)) * (tcR + 1) ≤ 130 * 40000000002 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      exact mul_le_mul h1a hsq (Real.sqrt_nonneg _) (by positivity)
    have h2 : 900 / Q48R + 130 * 40000000002 * 300 / Q96R ≤ 1 / 100000 := by unfold Q48R Q48 Q96R; norm_num
    have h3 : (850 + 8 * (r : ℝ)) / Q48R ≤ 900 / Q48R := div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
    have h4 : (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R ≤ 130 * 40000000002 * 300 / Q96R :=
      div_le_div_of_nonneg_right h1 Q96R_pos.le
    linarith
  have hinvSq : 1 / Real.sqrt n ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))]
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hnormA : ‖cn48Val a‖ ≤ 1.01 := by
    have htar : ‖dirTerm tcR n * (xR : ℂ) ^ r‖ ≤ 1.007 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_dirTerm tcR hn]
      have hp : |xR| ^ r ≤ (1.001 : ℝ) ^ 6 := (pow_le_pow_left₀ (abs_nonneg _) hxB r).trans (pow_le_pow_right₀ (by norm_num) hr)
      calc _ ≤ 1 * (1.001 : ℝ) ^ 6 := mul_le_mul hinvSq hp (by positivity) (by norm_num)
        _ ≤ 1.007 := by norm_num
    have := norm_sub_norm_le (cn48Val a) (dirTerm tcR n * (xR : ℂ) ^ r)
    linarith
  have hxAbs : |n48Val x48| ≤ 2 := by
    have hq : (5.05 : ℝ) / Q48R ≤ 0.5 := by unfold Q48R Q48; norm_num
    linarith [abs_sub_abs_le_abs_sub (n48Val x48) xR]
  have hmr := n48Mul_approx (n48Mul_noUnder_of_abs (x := a.re) (y := x48)
    ((mul_le_mul ((Complex.abs_re_le_norm _).trans hnormA) hxAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hmi := n48Mul_approx (n48Mul_noUnder_of_abs (x := a.im) (y := x48)
    ((mul_le_mul ((Complex.abs_im_le_norm _).trans hnormA) hxAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hmulN : ‖cn48Val a' - cn48Val a * (n48Val x48 : ℂ)‖ ≤ 1.42 / Q48R := by
    refine (complex_norm_le_sqrt2_of_coords (ε := 1 / Q48R) (by positivity) ?_ ?_).trans_eq (mul_one_div 1.42 Q48R)
    · rw [Complex.sub_re, cn48Val_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, cn48Val_re]
      exact hmr
    · rw [Complex.sub_im, cn48Val_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, cn48Val_im]
      exact hmi
  have hsp : cn48Val a * (n48Val x48 : ℂ) - dirTerm tcR n * (xR : ℂ) ^ (r + 1) =
      cn48Val a * ((n48Val x48 - xR : ℝ) : ℂ) +
      (cn48Val a - dirTerm tcR n * (xR : ℂ) ^ r) * (xR : ℂ) := by
    rw [pow_succ]; push_cast; ring
  have hA : ‖cn48Val a * ((n48Val x48 - xR : ℝ) : ℂ)‖ ≤ 5.11 / Q48R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 1.01 * (5.05 / Q48R) := mul_le_mul hnormA hxErr (abs_nonneg _) (by norm_num)
      _ ≤ 5.11 / Q48R := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
  have hB : ‖(cn48Val a - dirTerm tcR n * (xR : ℂ) ^ r) * (xR : ℂ)‖ ≤
      1.001 * ((850 + 8 * (r : ℝ)) / Q48R + (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hxB ha (norm_nonneg _) (by norm_num)
  have hAB : ‖cn48Val a * (n48Val x48 : ℂ) - dirTerm tcR n * (xR : ℂ) ^ (r + 1)‖ ≤
      5.11 / Q48R + 1.001 * ((850 + 8 * (r : ℝ)) / Q48R + (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R) := by
    rw [hsp]; exact (norm_add_le _ _).trans (add_le_add hA hB)
  have htri := (norm_sub_le_norm_sub_add_norm_sub (cn48Val a') (cn48Val a * (n48Val x48 : ℂ))
    (dirTerm tcR n * (xR : ℂ) ^ (r + 1))).trans (add_le_add hmulN hAB)
  have h48 : 1.42 / Q48R + 5.11 / Q48R + 1.001 * ((850 + 8 * (r : ℝ)) / Q48R) ≤
      (850 + 8 * ((r + 1 : Nat) : ℝ)) / Q48R := by
    have heq : 1.42 / Q48R + 5.11 / Q48R + 1.001 * ((850 + 8 * (r : ℝ)) / Q48R) =
        (6.53 + 1.001 * (850 + 8 * (r : ℝ))) / Q48R := by ring
    rw [heq]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le; push_cast; linarith
  have h96 : 1.001 * ((128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R) ≤
      (128 + 0.2 * ((r + 1 : Nat) : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
    have hpos : 0 ≤ (tcR + 1) * Real.sqrt n := by positivity
    have h1 : 1.001 * (128 + 0.2 * (r : ℝ)) ≤ 128 + 0.2 * ((r + 1 : Nat) : ℝ) := by push_cast; linarith
    calc 1.001 * ((128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n)
        = (1.001 * (128 + 0.2 * (r : ℝ))) * ((tcR + 1) * Real.sqrt n) := by ring
      _ ≤ (128 + 0.2 * ((r + 1 : Nat) : ℝ)) * ((tcR + 1) * Real.sqrt n) := mul_le_mul_of_nonneg_right h1 hpos
      _ = (128 + 0.2 * ((r + 1 : Nat) : ℝ)) * (tcR + 1) * Real.sqrt n := by ring
  linarith

private theorem binAcc8_getR_mk (r0 i0 r1 i1 r2 i2 r3 i3 r4 i4 r5 i5 r6 i6 r7 i7 : Nat) :
    ∀ r, (BinAcc8.mk r0 i0 r1 i1 r2 i2 r3 i3 r4 i4 r5 i5 r6 i6 r7 i7).getR r =
      match r with
      | 0 => ⟨r0, i0⟩ | 1 => ⟨r1, i1⟩ | 2 => ⟨r2, i2⟩ | 3 => ⟨r3, i3⟩
      | 4 => ⟨r4, i4⟩ | 5 => ⟨r5, i5⟩ | 6 => ⟨r6, i6⟩ | 7 => ⟨r7, i7⟩ | _ => CN48.zero
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

private theorem binAcc8_addTerm_getR (R z0 : Nat)
    (c0r c0i c1r c1i c2r c2i c3r c3i c4r c4i c5r c5i c6r c6i c7r c7i : Nat)
    (r : Nat) (hr : r < R) (hR : R ≤ 8) :
    (if Nat.ble R 6 then
       BinAcc8.mk c0r c0i c1r c1i c2r c2i c3r c3i c4r c4i c5r c5i z0 z0 z0 z0
     else if Nat.beq R 7 then
       BinAcc8.mk c0r c0i c1r c1i c2r c2i c3r c3i c4r c4i c5r c5i c6r c6i z0 z0
     else
       BinAcc8.mk c0r c0i c1r c1i c2r c2i c3r c3i c4r c4i c5r c5i c6r c6i c7r c7i).getR r =
    match r with
    | 0 => ⟨c0r, c0i⟩ | 1 => ⟨c1r, c1i⟩ | 2 => ⟨c2r, c2i⟩ | 3 => ⟨c3r, c3i⟩
    | 4 => ⟨c4r, c4i⟩ | 5 => ⟨c5r, c5i⟩ | 6 => ⟨c6r, c6i⟩ | 7 => ⟨c7r, c7i⟩ | _ => CN48.zero := by
  by_cases h6 : Nat.ble R 6 = true
  · rw [if_pos h6, binAcc8_getR_mk]
    have hr6 : r < 6 := Nat.lt_of_lt_of_le hr (Nat.le_of_ble_eq_true h6)
    rcases r with _ | _ | _ | _ | _ | _ | r
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd hr6 (Nat.not_lt.mpr (Nat.le_add_left 6 r))
  · rw [if_neg h6]
    by_cases h7 : Nat.beq R 7 = true
    · rw [if_pos h7, binAcc8_getR_mk]
      have hr7 : r < 7 := Nat.eq_of_beq_eq_true h7 ▸ hr
      rcases r with _ | _ | _ | _ | _ | _ | _ | r
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd hr7 (Nat.not_lt.mpr (Nat.le_add_left 7 r))
    · rw [if_neg h7, binAcc8_getR_mk]
      have hr8 : r < 8 := Nat.lt_of_lt_of_le hr hR
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd hr8 (Nat.not_lt.mpr (Nat.le_add_left 8 r))

theorem binAcc8_addTerm_good {tcR halfDuR ukR xR : ℝ} {R n x48 : Nat}
    {ns : Finset Nat} {b : BinAcc8} {rot : CN48}
    (hR : R ≤ 8) (hn1 : 1 ≤ n) (hnLe : n ≤ 80000) (hnotmem : n ∉ ns)
    (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001)
    (hnsLe : ∀ m ∈ ns, m ≤ 80000) (hcard : ns.card ≤ 80000)
    (hsum' : ∑ m ∈ insert n ns, (1 : ℝ) / Real.sqrt m ≤ 570)
    (hxEq : xR = (Real.log n - ukR) / halfDuR)
    (hxB : |xR| ≤ 1.001) (hxErr : |n48Val x48 - xR| ≤ 5.05 / Q48R)
    (hrot : ‖cn48Val rot - dirTerm tcR n‖ ≤ 850 / Q48R + 128 * (tcR + 1) * Real.sqrt n / Q96R)
    (hb : b.Good tcR halfDuR ukR R ns) :
    (b.addTerm R x48 rot).Good tcR halfDuR ukR R (insert n ns) := by
  have hns' : ∀ m ∈ insert n ns, 1 ≤ m ∧ |(Real.log m - ukR) / halfDuR| ≤ 1.002 := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmem
    · exact ⟨hn1, by rw [← hxEq]; linarith⟩
    · exact hb.1 m hmem
  refine ⟨hns', hsum', ?_⟩
  -- Match `BinAcc8.addTerm`'s exact linear component chain (no exponential `.re`/`.im` doubling!)
  set a0r := rot.re; set a0i := rot.im
  set a1r := n48Mul a0r x48; set a1i := n48Mul a0i x48
  set a2r := n48Mul a1r x48; set a2i := n48Mul a1i x48
  set a3r := n48Mul a2r x48; set a3i := n48Mul a2i x48
  set a4r := n48Mul a3r x48; set a4i := n48Mul a3i x48
  set a5r := n48Mul a4r x48; set a5i := n48Mul a4i x48
  set a6r := n48Mul a5r x48; set a6i := n48Mul a5i x48
  set a7r := n48Mul a6r x48; set a7i := n48Mul a6i x48
  have ha0 : ‖cn48Val ⟨a0r, a0i⟩ - dirTerm tcR n * (xR : ℂ) ^ 0‖ ≤
      (850 + 8 * (0 : ℝ)) / Q48R + (128 + 0.2 * (0 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    simpa [a0r, a0i] using hrot
  have ha1 : ‖cn48Val ⟨a1r, a1i⟩ - dirTerm tcR n * (xR : ℂ) ^ 1‖ ≤
      (850 + 8 * (1 : ℝ)) / Q48R + (128 + 0.2 * (1 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    have h := addTerm_step_pow hn1 hnLe (by decide : 0 ≤ 6) htc0 htcLe hxB hxErr (by simpa using ha0)
    rw [show ((0 + 1 : Nat) : ℝ) = (1 : ℝ) by norm_num] at h; exact h
  have ha2 : ‖cn48Val ⟨a2r, a2i⟩ - dirTerm tcR n * (xR : ℂ) ^ 2‖ ≤
      (850 + 8 * (2 : ℝ)) / Q48R + (128 + 0.2 * (2 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    have h := addTerm_step_pow hn1 hnLe (by decide : 1 ≤ 6) htc0 htcLe hxB hxErr (by simpa using ha1)
    rw [show ((1 + 1 : Nat) : ℝ) = (2 : ℝ) by norm_num] at h; exact h
  have ha3 : ‖cn48Val ⟨a3r, a3i⟩ - dirTerm tcR n * (xR : ℂ) ^ 3‖ ≤
      (850 + 8 * (3 : ℝ)) / Q48R + (128 + 0.2 * (3 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    have h := addTerm_step_pow hn1 hnLe (by decide : 2 ≤ 6) htc0 htcLe hxB hxErr ha2
    rw [show ((2 + 1 : Nat) : ℝ) = (3 : ℝ) by norm_num] at h; exact h
  have ha4 : ‖cn48Val ⟨a4r, a4i⟩ - dirTerm tcR n * (xR : ℂ) ^ 4‖ ≤
      (850 + 8 * (4 : ℝ)) / Q48R + (128 + 0.2 * (4 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    have h := addTerm_step_pow hn1 hnLe (by decide : 3 ≤ 6) htc0 htcLe hxB hxErr ha3
    rw [show ((3 + 1 : Nat) : ℝ) = (4 : ℝ) by norm_num] at h; exact h
  have ha5 : ‖cn48Val ⟨a5r, a5i⟩ - dirTerm tcR n * (xR : ℂ) ^ 5‖ ≤
      (850 + 8 * (5 : ℝ)) / Q48R + (128 + 0.2 * (5 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    have h := addTerm_step_pow hn1 hnLe (by decide : 4 ≤ 6) htc0 htcLe hxB hxErr ha4
    rw [show ((4 + 1 : Nat) : ℝ) = (5 : ℝ) by norm_num] at h; exact h
  have ha6 : ‖cn48Val ⟨a6r, a6i⟩ - dirTerm tcR n * (xR : ℂ) ^ 6‖ ≤
      (850 + 8 * (6 : ℝ)) / Q48R + (128 + 0.2 * (6 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    have h := addTerm_step_pow hn1 hnLe (by decide : 5 ≤ 6) htc0 htcLe hxB hxErr ha5
    rw [show ((5 + 1 : Nat) : ℝ) = (6 : ℝ) by norm_num] at h; exact h
  have ha7 : ‖cn48Val ⟨a7r, a7i⟩ - dirTerm tcR n * (xR : ℂ) ^ 7‖ ≤
      (850 + 8 * (7 : ℝ)) / Q48R + (128 + 0.2 * (7 : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R := by
    have h := addTerm_step_pow hn1 hnLe (by decide : 6 ≤ 6) htc0 htcLe hxB hxErr ha6
    rw [show ((6 + 1 : Nat) : ℝ) = (7 : ℝ) by norm_num] at h; exact h
  have haddOne : ∀ (r : Nat) (ar : CN48), r < R →
      ‖cn48Val ar - dirTerm tcR n * (xR : ℂ) ^ r‖ ≤
        920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R →
      ‖cn48Val ⟨n48Add (b.getR r).re ar.re, n48Add (b.getR r).im ar.im⟩ -
        binTarget tcR halfDuR ukR (insert n ns) r‖ ≤ binSieveErr tcR (insert n ns) := by
    intro r ar hr har
    have ⟨hbR, hbI⟩ := binAcc8_norm_le hR htc0 htcLe hnsLe hcard hb hr
    have haNorm : ‖cn48Val ar‖ ≤ 2 := by
      have hq : 920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R ≤ 0.5 := by
        have hsq : Real.sqrt n ≤ 300 := by
          have hnR : (n : ℝ) ≤ 80000 := by exact_mod_cast hnLe
          have : (n : ℝ) ≤ 300 ^ 2 := by linarith
          exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
        have h1 : 130 * (tcR + 1) * Real.sqrt n ≤ 130 * 40000000002 * 300 := by
          have := mul_le_mul (by linarith : tcR + 1 ≤ 40000000002) hsq (Real.sqrt_nonneg _) (by norm_num)
          linarith
        have h2 : 920 / Q48R + 130 * 40000000002 * 300 / Q96R ≤ 0.5 := by unfold Q48R Q48 Q96R; norm_num
        linarith [div_le_div_of_nonneg_right h1 Q96R_pos.le]
      have htar : ‖dirTerm tcR n * (xR : ℂ) ^ r‖ ≤ 1.01 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_dirTerm tcR hn1]
        have hinv : 1 / Real.sqrt n ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))]
          simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn1)
        have hp : |xR| ^ r ≤ (1.001 : ℝ) ^ 7 := (pow_le_pow_left₀ (abs_nonneg _) hxB r).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        calc _ ≤ 1 * (1.001 : ℝ) ^ 7 := mul_le_mul hinv hp (by positivity) (by norm_num)
          _ ≤ 1.01 := by norm_num
      have := norm_sub_norm_le (cn48Val ar) (dirTerm tcR n * (xR : ℂ) ^ r); linarith
    have hbRIn := n48Val_in_B48_of_abs (x := (b.getR r).re) (by linarith only [hbR])
    have hbIIn := n48Val_in_B48_of_abs (x := (b.getR r).im) (by linarith only [hbI])
    have haRIn := n48Val_in_B48_of_abs (x := ar.re)
      ((Complex.abs_re_le_norm (cn48Val ar)).trans (by linarith only [haNorm]))
    have haIIn := n48Val_in_B48_of_abs (x := ar.im)
      ((Complex.abs_im_le_norm (cn48Val ar)).trans (by linarith only [haNorm]))
    have hreGe : B48 ≤ (b.getR r).re + ar.re := by
      have h1 := hbRIn.1; have h2 := haRIn.1; unfold B48 at h1 h2 ⊢; omega
    have himGe : B48 ≤ (b.getR r).im + ar.im := by
      have h1 := hbIIn.1; have h2 := haIIn.1; unfold B48 at h1 h2 ⊢; omega
    have hcnEq : cn48Val ⟨n48Add (b.getR r).re ar.re, n48Add (b.getR r).im ar.im⟩ =
        cn48Val (b.getR r) + cn48Val ar := by
      apply Complex.ext
      · rw [cn48Val_re, Complex.add_re, cn48Val_re, cn48Val_re]; dsimp only; exact n48Add_val hreGe
      · rw [cn48Val_im, Complex.add_im, cn48Val_im, cn48Val_im]; dsimp only; exact n48Add_val himGe
    rw [hcnEq]
    unfold binTarget binSieveErr
    rw [Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ← hxEq]
    have hsp : (cn48Val (b.getR r) + cn48Val ar) - (dirTerm tcR n * (xR : ℂ) ^ r + binTarget tcR halfDuR ukR ns r) =
        (cn48Val ar - dirTerm tcR n * (xR : ℂ) ^ r) + (cn48Val (b.getR r) - binTarget tcR halfDuR ukR ns r) := by ring
    change ‖(cn48Val (b.getR r) + cn48Val ar) - (dirTerm tcR n * (xR : ℂ) ^ r + binTarget tcR halfDuR ukR ns r)‖ ≤ _
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add har (hb.2.2 r hr))
  have hle920 : ∀ (r : Nat), r ≤ 7 →
      (850 + 8 * (r : ℝ)) / Q48R + (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n / Q96R ≤
      920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R := by
    intro r hr7
    have hrR : (r : ℝ) ≤ 7 := by exact_mod_cast hr7
    refine add_le_add (div_le_div_of_nonneg_right (by linarith) Q48R_pos.le)
      (div_le_div_of_nonneg_right ?_ Q96R_pos.le)
    have hpos : 0 ≤ (tcR + 1) * Real.sqrt n := by positivity
    have : (128 + 0.2 * (r : ℝ)) ≤ 130 := by linarith
    calc (128 + 0.2 * (r : ℝ)) * (tcR + 1) * Real.sqrt n
        = (128 + 0.2 * (r : ℝ)) * ((tcR + 1) * Real.sqrt n) := by ring
      _ ≤ 130 * ((tcR + 1) * Real.sqrt n) := mul_le_mul_of_nonneg_right this hpos
      _ = 130 * (tcR + 1) * Real.sqrt n := by ring
  intro r hr
  have hget : (b.addTerm R x48 rot).getR r =
      match r with
      | 0 => ⟨n48Add b.r0 a0r, n48Add b.i0 a0i⟩
      | 1 => ⟨n48Add b.r1 a1r, n48Add b.i1 a1i⟩
      | 2 => ⟨n48Add b.r2 a2r, n48Add b.i2 a2i⟩
      | 3 => ⟨n48Add b.r3 a3r, n48Add b.i3 a3i⟩
      | 4 => ⟨n48Add b.r4 a4r, n48Add b.i4 a4i⟩
      | 5 => ⟨n48Add b.r5 a5r, n48Add b.i5 a5i⟩
      | 6 => ⟨n48Add b.r6 a6r, n48Add b.i6 a6i⟩
      | 7 => ⟨n48Add b.r7 a7r, n48Add b.i7 a7i⟩
      | _ => CN48.zero :=
    binAcc8_addTerm_getR R B48
      (n48Add b.r0 a0r) (n48Add b.i0 a0i) (n48Add b.r1 a1r) (n48Add b.i1 a1i)
      (n48Add b.r2 a2r) (n48Add b.i2 a2i) (n48Add b.r3 a3r) (n48Add b.i3 a3i)
      (n48Add b.r4 a4r) (n48Add b.i4 a4i) (n48Add b.r5 a5r) (n48Add b.i5 a5i)
      (n48Add b.r6 a6r) (n48Add b.i6 a6i) (n48Add b.r7 a7r) (n48Add b.i7 a7i) r hr hR
  rw [hget]
  match r with
  | 0 => exact haddOne 0 ⟨a0r, a0i⟩ hr (ha0.trans (by simpa using hle920 0 (by decide)))
  | 1 => exact haddOne 1 ⟨a1r, a1i⟩ hr (ha1.trans (by simpa using hle920 1 (by decide)))
  | 2 => exact haddOne 2 ⟨a2r, a2i⟩ hr (ha2.trans (hle920 2 (by decide)))
  | 3 => exact haddOne 3 ⟨a3r, a3i⟩ hr (ha3.trans (hle920 3 (by decide)))
  | 4 => exact haddOne 4 ⟨a4r, a4i⟩ hr (ha4.trans (hle920 4 (by decide)))
  | 5 => exact haddOne 5 ⟨a5r, a5i⟩ hr (ha5.trans (hle920 5 (by decide)))
  | 6 => exact haddOne 6 ⟨a6r, a6i⟩ hr (ha6.trans (hle920 6 (by decide)))
  | 7 => exact haddOne 7 ⟨a7r, a7i⟩ hr (ha7.trans (hle920 7 (by decide)))
  | r' + 8 => exact absurd (Nat.lt_of_lt_of_le hr hR) (Nat.not_lt.mpr (Nat.le_add_left 8 r'))


end Buthe.StageTwo.Opt.OSBridge
