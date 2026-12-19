import Opt.FastEndpoint
import Buthe.StageTwo.BandHead
import PackedBand

namespace Buthe.StageTwo.Opt

open Complex Finset Native Enclosure DirichletInterpolation SharedBand HighEndpoint ZetaWindow

/-! # Fast 128-bit Few-Block Mid-Log Band + Downcast Adapter + Single-`rfl` Page Verifier

Provides two zero-`sorry` Dirichlet head-sum evaluators feeding into `Opt.FastEndpoint`:
1. **`FewBlockBand` (Mid-Log Anchored)**: pulls out the mid-log phase `exp(-i * μ * δ)` so
   log-spread is cut in half; covers `[1, 467)` on `|δ| ≤ 4.5` in just **4 blocks** (vs 191 in v4),
   and builds band coefficients via multiplicative factorization `n = p * m` (only primes call `log`/`cosSin`).
2. **`DowncastBand` (Drop-in v4 Packet Adapter)**: downcasts existing 244-bit `Hello094Packets`
   to 128-bit and short-circuits singleton blocks (`stop = first + 1`) with zero polynomial work.
-/

/-! ### Part 1: Mid-Log Anchored Few-Block Band -/

noncomputable def midCoeff (center mu : ℝ) (first stop k : Nat) : ℂ :=
  ∑ n ∈ Ico first stop, (n : ℂ) ^ (-(1 / 2 + I * center)) *
    (-I * ((Real.log n - mu : ℝ) : ℂ)) ^ k

noncomputable def midPhase (mu delta : ℝ) : ℂ :=
  Complex.exp (-I * (mu : ℂ) * (delta : ℂ))

theorem midPhase_norm (mu delta : ℝ) : ‖midPhase mu delta‖ = 1 := by
  have arg : -I * (mu : ℂ) * (delta : ℂ) = ((-(mu * delta) : ℝ) : ℂ) * I := by push_cast; ring
  rw [midPhase, arg, Complex.norm_exp_ofReal_mul_I]

private theorem mid_term_at_offset (center delta mu : ℝ) (n : Nat) (hn : 0 < n) :
    (n : ℂ) ^ (-(1 / 2 + I * (center + delta))) =
      midPhase mu delta *
        ((n : ℂ) ^ (-(1 / 2 + I * center)) *
          Complex.exp ((-I * ((Real.log n - mu : ℝ) : ℂ)) * delta)) := by
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have lg : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ n)]
  rw [Complex.cpow_def_of_ne_zero nz, Complex.cpow_def_of_ne_zero nz, lg, midPhase]
  simp only [← Complex.exp_add, Complex.ofReal_sub]
  congr 1; ring

theorem mid_block_error (center delta mu u : ℝ) (first stop K : Nat) (pos : 0 < first)
    (spread : ∀ n ∈ Ico first stop, |delta| * |Real.log n - mu| ≤ u)
    (small : u < K + 1) :
    ‖(∑ n ∈ Ico first stop, (n : ℂ) ^ (-(1 / 2 + I * (center + delta)))) -
       midPhase mu delta * (∑ k ∈ range K,
         midCoeff center mu first stop k * (delta : ℂ) ^ k / k.factorial)‖
      ≤ (stop - first : Nat) * DirichletInterpolation.radius u K := by
  let a (n : Nat) : ℂ := (n : ℂ) ^ (-(1 / 2 + I * center))
  let b (n : Nat) : ℂ := -I * ((Real.log n - mu : ℝ) : ℂ)
  have actual : (∑ n ∈ Ico first stop, (n : ℂ) ^ (-(1 / 2 + I * (center + delta)))) =
      midPhase mu delta * ∑ n ∈ Ico first stop, a n * Complex.exp (b n * delta) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun n hn => mid_term_at_offset center delta mu n (pos.trans_le (mem_Ico.mp hn).1)
  have poly : (∑ k ∈ range K, midCoeff center mu first stop k * (delta : ℂ) ^ k / k.factorial) =
      ∑ n ∈ Ico first stop, a n * ∑ k ∈ range K, (b n * delta) ^ k / k.factorial := by
    unfold midCoeff
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_pow]; dsimp [a, b]; ring
  rw [actual, poly, ← mul_sub, norm_mul, midPhase_norm, one_mul, ← sum_sub_distrib]
  calc _ ≤ ∑ n ∈ Ico first stop, ‖a n * Complex.exp (b n * delta) -
              a n * ∑ k ∈ range K, (b n * delta) ^ k / k.factorial‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ico first stop, DirichletInterpolation.radius u K := by
        apply sum_le_sum; intro n hn
        have np : 0 < n := pos.trans_le (mem_Ico.mp hn).1
        have amp : ‖a n‖ ≤ 1 := by
          dsimp [a]
          rw [Complex.norm_natCast_cpow_of_pos np]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast np) (by simp)
        have z : ‖b n * (delta : ℂ)‖ ≤ u := by
          simpa only [b, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_comm] using spread n hn
        rw [← mul_sub, norm_mul]
        calc _ ≤ 1 * ‖Complex.exp (b n * delta) - ∑ k ∈ range K, (b n * delta) ^ k / k.factorial‖ :=
              mul_le_mul_of_nonneg_right amp (norm_nonneg _)
          _ ≤ DirichletInterpolation.radius u K := by
              rw [one_mul]; exact DirichletInterpolation.exp_tail _ u K z small
    _ = _ := by simp

/-- Monotonicity of `log` makes the spread bound hold for all `n ∈ [first, stop)` from endpoints alone! -/
theorem log_spread_of_endpoints {first stop : Nat} {mu halfSpread : ℝ} (hpos : 0 < first)
    (hlo : mu - halfSpread ≤ Real.log first)
    (hhi : Real.log (stop - 1) ≤ mu + halfSpread) :
    ∀ n ∈ Ico first stop, |Real.log n - mu| ≤ halfSpread := by
  intro n hn
  obtain ⟨hfn, hns⟩ := mem_Ico.mp hn
  have hfpos : (0 : ℝ) < first := by exact_mod_cast hpos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos.trans_le hfn
  have h1 : Real.log first ≤ Real.log n := Real.log_le_log hfpos (by exact_mod_cast hfn)
  have h2 : Real.log n ≤ Real.log (stop - 1) := by
    have hns' : (n : ℝ) ≤ ((stop - 1 : Nat) : ℝ) := by exact_mod_cast (show n ≤ stop - 1 by omega)
    exact Real.log_le_log hnpos (by simpa [Nat.cast_sub (by omega : 1 ≤ stop)] using hns')
  rw [abs_le]; constructor <;> linarith

/-! ### Packed 128-bit Mid-Log Block & Weights -/

abbrev B128_BOUND : Nat := 2 ^ (BITS + 20)
abbrev B128_STRIDE : Nat := 2 * (BITS + 21) + 8

set_option exponentiation.threshold 512 in
private theorem b128_room (K : Nat) (hK : K ≤ 128) :
    K * ((2 * B128_BOUND) * (2 * B128_BOUND)) ≤ 2 ^ B128_STRIDE := by
  have h1 : 128 * ((2 * B128_BOUND) * (2 * B128_BOUND)) ≤ 2 ^ B128_STRIDE := by decide
  exact (Nat.mul_le_mul_right _ hK).trans h1

structure MidBlock where
  first : Nat
  stop : Nat
  deg : Nat
  mu : F128
  truncRad : Nat       -- certified upper bound on `(stop - first) * radius u deg * Q`
  re : PackedVec128
  im : PackedVec128
  deriving Repr

/-- Build weights `δ^k / k!` for `0 ≤ k < deg`. -/
def weights128Aux (off : F128) : Nat → Nat → F128 → List F128
  | 0, _, _ => []
  | n + 1, k, a => a :: weights128Aux off n (k + 1) ((a.mul off).divNat (k + 1))

theorem weights128Aux_spec {off : F128} {x : ℝ} (hx : off.Encloses x) :
    ∀ n k (a : F128), a.Encloses (x ^ k / k.factorial) →
      (weights128Aux off n k a).length = n ∧
      ∀ i < n, ((weights128Aux off n k a).getD i F128.zero).Encloses (x ^ (k + i) / (k + i).factorial)
  | 0, _, _, _ => by simp [weights128Aux]
  | n + 1, k, a, ha => by
    have hnext : ((a.mul off).divNat (k + 1)).Encloses (x ^ (k + 1) / (k + 1).factorial) := by
      convert F128.divNat_encloses (Nat.succ_pos k) (F128.mul_encloses ha hx) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; field_simp
    obtain ⟨len, hv⟩ := weights128Aux_spec hx n (k + 1) _ hnext
    refine ⟨by simp [weights128Aux, len], ?_⟩
    intro i hi
    cases i with
    | zero => simpa [weights128Aux] using ha
    | succ i => simpa [weights128Aux, Nat.add_right_comm, Nat.add_assoc] using hv i (by omega)

def weightVec128 (deg : Nat) (off : F128) : Option PackedW128 :=
  let ws := weights128Aux off deg 0 (F128.ofInt 1)
  if fits128 B128_BOUND ws then some (packW128 B128_STRIDE B128_BOUND ws) else none

/-- Certificate that a `MidBlock` is valid for center `centerR`, anchor `muR`, on offsets `|δ| ≤ maxDelta`. -/
structure MidBlock.ValidAt (centerR maxDelta muR : ℝ) (b : MidBlock) : Prop where
  hPos : 0 < b.first
  hLe : b.first ≤ b.stop
  hDegPos : 0 < b.deg
  hDegLe : b.deg ≤ 128
  hMu : b.mu.Encloses muR
  hSpread : ∃ u : ℝ, u < b.deg + 1 ∧
    (∀ n ∈ Ico b.first b.stop, maxDelta * |Real.log n - muR| ≤ u) ∧
    (b.stop - b.first : Nat) * DirichletInterpolation.radius u b.deg ≤ (b.truncRad : ℝ) / (Q : Nat)
  hPacked : ∃ coeffs : List C128,
    coeffs.length = b.deg ∧
    fits128 B128_BOUND (coeffs.map Prod.fst) = true ∧
    fits128 B128_BOUND (coeffs.map Prod.snd) = true ∧
    b.re = packVec128 B128_STRIDE B128_BOUND (coeffs.map Prod.fst) ∧
    b.im = packVec128 B128_STRIDE B128_BOUND (coeffs.map Prod.snd) ∧
    ∀ k < b.deg, C128.Encloses (coeffs.getD k C128.zero) (midCoeff centerR muR b.first b.stop k)

def MidBlock.Valid (centerR maxDelta : ℝ) (b : MidBlock) : Prop :=
  ∃ muR : ℝ, b.ValidAt centerR maxDelta muR

@[inline] def evalMidBlock (b : MidBlock) (rot : F128 × F128) (w : PackedW128) : C128 :=
  let poly : C128 :=
    (kronDot128 B128_STRIDE b.deg B128_BOUND B128_BOUND b.re w,
     kronDot128 B128_STRIDE b.deg B128_BOUND B128_BOUND b.im w)
  let r := C128.mul (rot.1, rot.2.neg) poly
  r.addRad b.truncRad

theorem evalMidBlock_encloses {centerR maxDelta muR delta : ℝ} {b : MidBlock}
    (hb : b.ValidAt centerR maxDelta muR) (hDelta : |delta| ≤ maxDelta)
    {off : F128} (hoff : off.Encloses delta)
    {w : PackedW128} (hw : weightVec128 b.deg off = some w)
    {rot : F128 × F128}
    (hcos : rot.1.Encloses (Real.cos (muR * delta)))
    (hsin : rot.2.Encloses (Real.sin (muR * delta))) :
    C128.Encloses (evalMidBlock b rot w)
      (BSN.dirichletBlockValue (1 / 2 + I * ((centerR + delta : ℝ) : ℂ)) b.first (b.stop - b.first)) := by
  obtain ⟨coeffs, hLen, hFitRe, hFitIm, hPackRe, hPackIm, hCoeffs⟩ := hb.hPacked
  let ws := weights128Aux off b.deg 0 (F128.ofInt 1)
  obtain ⟨wl, wx⟩ := weights128Aux_spec hoff b.deg 0 (F128.ofInt 1)
    (by simpa using F128.ofInt_encloses 1)
  have hwf : fits128 B128_BOUND ws = true := by
    unfold weightVec128 at hw; dsimp only at hw
    split at hw
    · assumption
    · cases hw
  have hweq : packW128 B128_STRIDE B128_BOUND ws = w := by
    unfold weightVec128 at hw; dsimp only at hw
    change (if fits128 B128_BOUND ws = true then some (packW128 B128_STRIDE B128_BOUND ws) else none) = some w at hw
    rw [if_pos hwf] at hw
    exact Option.some.inj hw
  have hRePoly : (kronDot128 B128_STRIDE b.deg B128_BOUND B128_BOUND b.re w).Encloses
      (∑ k ∈ range b.deg, (midCoeff centerR muR b.first b.stop k * (delta : ℂ) ^ k / k.factorial).re) := by
    rw [hPackRe, ← hweq]
    have hdot := kronDot128_encloses hb.hDegPos (by simp [hLen]) wl
      (b128_room b.deg hb.hDegLe) hFitRe hwf
      (f := fun k => (midCoeff centerR muR b.first b.stop k).re)
      (g := fun k => delta ^ k / k.factorial)
      (fun i hi => by
        have h1 : i < coeffs.length := hLen.symm ▸ hi
        rw [List.getD_eq_getElem _ _ (by simp [h1]), List.getElem_map]
        have hc := hCoeffs i hi
        rw [List.getD_eq_getElem _ _ h1] at hc
        exact hc.1)
      (fun i hi => by simpa [ws] using wx i hi)
    convert hdot using 1
    apply Finset.sum_congr rfl; intro k _
    simp [← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.mul_re,
      mul_div_assoc]
  have hImPoly : (kronDot128 B128_STRIDE b.deg B128_BOUND B128_BOUND b.im w).Encloses
      (∑ k ∈ range b.deg, (midCoeff centerR muR b.first b.stop k * (delta : ℂ) ^ k / k.factorial).im) := by
    rw [hPackIm, ← hweq]
    have hdot := kronDot128_encloses hb.hDegPos (by simp [hLen]) wl
      (b128_room b.deg hb.hDegLe) hFitIm hwf
      (f := fun k => (midCoeff centerR muR b.first b.stop k).im)
      (g := fun k => delta ^ k / k.factorial)
      (fun i hi => by
        have h1 : i < coeffs.length := hLen.symm ▸ hi
        rw [List.getD_eq_getElem _ _ (by simp [h1]), List.getElem_map]
        have hc := hCoeffs i hi
        rw [List.getD_eq_getElem _ _ h1] at hc
        exact hc.2)
      (fun i hi => by simpa [ws] using wx i hi)
    convert hdot using 1
    apply Finset.sum_congr rfl; intro k _
    simp [← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.mul_im,
      mul_div_assoc]
  have hPoly : C128.Encloses (kronDot128 B128_STRIDE b.deg B128_BOUND B128_BOUND b.re w,
      kronDot128 B128_STRIDE b.deg B128_BOUND B128_BOUND b.im w)
      (∑ k ∈ range b.deg, midCoeff centerR muR b.first b.stop k * (delta : ℂ) ^ k / k.factorial) :=
    ⟨by simpa [Complex.re_sum] using hRePoly, by simpa [Complex.im_sum] using hImPoly⟩
  have hPhase : C128.Encloses (rot.1, rot.2.neg) (midPhase muR delta) := by
    have arg : -I * (muR : ℂ) * (delta : ℂ) = ((-(muR * delta) : ℝ) : ℂ) * I := by push_cast; ring
    rw [midPhase, arg]
    constructor
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]; exact hcos
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]; exact F128.neg_encloses hsin
  have hVal := C128.mul_encloses hPhase hPoly
  obtain ⟨u, huSmall, huSpread, huRad⟩ := hb.hSpread
  have herr := mid_block_error centerR delta muR u b.first b.stop b.deg hb.hPos
    (fun n hn => (mul_le_mul_of_nonneg_right hDelta (abs_nonneg _)).trans (huSpread n hn)) huSmall
  unfold evalMidBlock BSN.dirichletBlockValue
  rw [Nat.add_sub_of_le hb.hLe]
  have hcast : (1 / 2 + I * ((centerR + delta : ℝ) : ℂ)) = 1 / 2 + I * ((centerR : ℂ) + (delta : ℂ)) := by
    push_cast; ring
  rw [hcast]
  constructor
  · exact F128.encloses_of_abs_le hVal.1 ((Complex.abs_re_le_norm _).trans herr) huRad
  · exact F128.encloses_of_abs_le hVal.2 ((Complex.abs_im_le_norm _).trans herr) huRad

/-- Evaluate a list of `MidBlock`s at BOTH endpoints `(lo, hi)` using ONLY ONE `cosSin128` per block! -/
def sumMidBlocksPair (offL deltaLR : F128) (wL wR : PackedW128) (acc : C128 × C128) :
    List MidBlock → Option (C128 × C128)
  | [] => some acc
  | b :: rest => do
    let rotL ← cosSin128 (b.mu.mul offL)
    let rotR ← deltaOrFull rotL (b.mu.mul deltaLR) (b.mu.mul (offL.add deltaLR))
    sumMidBlocksPair offL deltaLR wL wR
      (C128.add acc.1 (evalMidBlock b rotL wL), C128.add acc.2 (evalMidBlock b rotR wR)) rest

def MidBlocksGood (centerR maxDelta : ℝ) (deg : Nat) : Nat → Nat → List MidBlock → Prop
  | first, last, [] => first = last
  | first, last, b :: rest =>
    b.first = first ∧ b.deg = deg ∧ b.Valid centerR maxDelta ∧
      MidBlocksGood centerR maxDelta deg b.stop last rest

theorem sumMidBlocksPair_encloses {cn lo hi : Nat} {maxDelta : ℝ} {deg : Nat}
    {first last : Nat} {bs : List MidBlock} {wL wR : PackedW128} {acc res : C128 × C128}
    (hgood : MidBlocksGood (sfrac false cn (2 ^ 80)) maxDelta deg first last bs)
    (hLoW : |sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)| ≤ maxDelta)
    (hHiW : |sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)| ≤ maxDelta)
    (hwL : weightVec128 deg ((F128.ofQ80 lo).sub (F128.ofQ80 cn)) = some wL)
    (hwR : weightVec128 deg ((F128.ofQ80 hi).sub (F128.ofQ80 cn)) = some wR)
    (haccL : C128.Encloses acc.1 (BSN.headSumC (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) first))
    (haccR : C128.Encloses acc.2 (BSN.headSumC (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) first))
    (h : sumMidBlocksPair ((F128.ofQ80 lo).sub (F128.ofQ80 cn))
           ((F128.ofQ80 hi).sub (F128.ofQ80 lo)) wL wR acc bs = some res) :
    C128.Encloses res.1 (BSN.headSumC (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) last) ∧
    C128.Encloses res.2 (BSN.headSumC (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) last) := by
  induction bs generalizing first acc with
  | nil =>
    simp only [sumMidBlocksPair, Option.some.injEq] at h
    subst res
    change first = last at hgood
    subst hgood
    exact ⟨haccL, haccR⟩
  | cons b rest ih =>
    obtain ⟨hseam, hdeg, ⟨muR, hbV⟩, hrest⟩ := hgood
    subst hseam hdeg
    simp only [sumMidBlocksPair, bind, Option.bind_eq_some_iff] at h
    obtain ⟨rotL, hrotL, rotR, hrotR, hnext⟩ := h
    have hoffL : ((F128.ofQ80 lo).sub (F128.ofQ80 cn)).Encloses
        (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)) :=
      F128.sub_encloses (F128.ofQ80_encloses lo) (F128.ofQ80_encloses cn)
    have hdeltaLR : ((F128.ofQ80 hi).sub (F128.ofQ80 lo)).Encloses
        (sfrac false hi (2 ^ 80) - sfrac false lo (2 ^ 80)) :=
      F128.sub_encloses (F128.ofQ80_encloses hi) (F128.ofQ80_encloses lo)
    have hoffR : ((F128.ofQ80 hi).sub (F128.ofQ80 cn)).Encloses
        (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)) :=
      F128.sub_encloses (F128.ofQ80_encloses hi) (F128.ofQ80_encloses cn)
    have hrotLE := cosSin128_encloses (F128.mul_encloses hbV.hMu hoffL) hrotL
    have hsum : (((F128.ofQ80 lo).sub (F128.ofQ80 cn)).add ((F128.ofQ80 hi).sub (F128.ofQ80 lo))).Encloses
        (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)) := by
      convert F128.add_encloses hoffL hdeltaLR using 1; ring
    have harg : muR * (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)) +
        muR * (sfrac false hi (2 ^ 80) - sfrac false lo (2 ^ 80)) =
        muR * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)) := by ring
    have hrotRE : rotR.1.Encloses (Real.cos (muR * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)))) ∧
        rotR.2.Encloses (Real.sin (muR * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)))) := by
      have hr := deltaOrFull_encloses hrotLE (F128.mul_encloses hbV.hMu hdeltaLR)
        (harg ▸ F128.mul_encloses hbV.hMu hsum) hrotR
      rwa [harg] at hr
    have hblkL := evalMidBlock_encloses hbV hLoW hoffL hwL hrotLE.1 hrotLE.2
    have hblkR := evalMidBlock_encloses hbV hHiW hoffR hwR hrotRE.1 hrotRE.2
    rw [add_sub_cancel] at hblkL hblkR
    have haccL' : C128.Encloses (C128.add acc.1 (evalMidBlock b rotL wL))
        (BSN.headSumC (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) b.stop) := by
      rw [BSN.head_add_block _ b.first (b.stop - b.first) b.stop (Nat.ble_eq.mpr hbV.hPos)
        (Nat.beq_eq.mpr (Nat.add_sub_of_le hbV.hLe))]
      exact C128.add_encloses haccL hblkL
    have haccR' : C128.Encloses (C128.add acc.2 (evalMidBlock b rotR wR))
        (BSN.headSumC (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) b.stop) := by
      rw [BSN.head_add_block _ b.first (b.stop - b.first) b.stop (Nat.ble_eq.mpr hbV.hPos)
        (Nat.beq_eq.mpr (Nat.add_sub_of_le hbV.hLe))]
      exact C128.add_encloses haccR hblkR
    exact ih (acc := (C128.add acc.1 (evalMidBlock b rotL wL), C128.add acc.2 (evalMidBlock b rotR wR)))
      hrest haccL' haccR' hnext

/-- Complete Few-Block Band bundle: one `rfl` checks an entire page of boxes! -/
structure FastBand where
  cn : Nat
  maxDeltaQ80 : Nat     -- max allowed `|p - cn|` in Q80 units
  deg : Nat
  blocks : List MidBlock
  ctx : TailCtx
  deriving Repr

structure FastBand.Valid (band : FastBand) : Prop where
  hCtx : band.ctx.Valid
  hBlocks : MidBlocksGood (sfrac false band.cn (2 ^ 80))
    (sfrac false band.maxDeltaQ80 (2 ^ 80)) band.deg 1 band.ctx.N band.blocks

def checkBoxFast (band : FastBand) (bs : List F128) (b : Bracket) : Bool :=
  if Nat.ble b.lo (band.cn + band.maxDeltaQ80) && Nat.ble band.cn (b.lo + band.maxDeltaQ80) &&
     Nat.ble b.hi (band.cn + band.maxDeltaQ80) && Nat.ble band.cn (b.hi + band.maxDeltaQ80) then
    let offL := (F128.ofQ80 b.lo).sub (F128.ofQ80 band.cn)
    let offR := (F128.ofQ80 b.hi).sub (F128.ofQ80 band.cn)
    let deltaLR := (F128.ofQ80 b.hi).sub (F128.ofQ80 b.lo)
    match weightVec128 band.deg offL, weightVec128 band.deg offR with
    | some wL, some wR =>
      match sumMidBlocksPair offL deltaLR wL wR (C128.zero, C128.zero) band.blocks with
      | some (headL, headR) => checkPairWithHeads band.ctx bs b.lo b.hi headL headR
      | none => false
    | _, _ => false
  else false

def checkPageFast (band : FastBand) (boxes : List Bracket) : Bool :=
  let bs := bernTable128.take band.ctx.M
  boxes.all (checkBoxFast band bs)

private theorem q80_width_of_nat {p cn d : Nat} (h1 : p ≤ cn + d) (h2 : cn ≤ p + d) :
    |sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80)| ≤ sfrac false d (2 ^ 80) := by
  have hden : (0 : ℝ) < (2 ^ 80 : Nat) := by positivity
  simp only [sfrac_false_div, ← sub_div, abs_div, abs_of_pos hden, div_le_div_iff_of_pos_right hden, abs_le]
  have h1R : (p : ℝ) ≤ cn + d := by exact_mod_cast h1
  have h2R : (cn : ℝ) ≤ p + d := by exact_mod_cast h2
  constructor <;> linarith

theorem checkBoxFast_sound {band : FastBand} (hb : band.Valid) {bs : List F128}
    (hbsLen : bs.length = band.ctx.M) (hbs : BernGood128 1 bs) {b : Bracket}
    (hok : checkBoxFast band bs b = true) : HasZero b := by
  unfold checkBoxFast at hok
  dsimp only at hok
  split at hok
  · rename_i hw
    simp only [Bool.and_eq_true] at hw
    have hLoW := q80_width_of_nat (Nat.le_of_ble_eq_true hw.1.1.1) (Nat.le_of_ble_eq_true hw.1.1.2)
    have hHiW := q80_width_of_nat (Nat.le_of_ble_eq_true hw.1.2) (Nat.le_of_ble_eq_true hw.2)
    cases hwL : weightVec128 band.deg ((F128.ofQ80 b.lo).sub (F128.ofQ80 band.cn)) with
    | none => simp [hwL] at hok
    | some wL =>
      cases hwR : weightVec128 band.deg ((F128.ofQ80 b.hi).sub (F128.ofQ80 band.cn)) with
      | none => simp [hwL, hwR] at hok
      | some wR =>
        simp only [hwL, hwR] at hok
        cases hsum : sumMidBlocksPair ((F128.ofQ80 b.lo).sub (F128.ofQ80 band.cn))
            ((F128.ofQ80 b.hi).sub (F128.ofQ80 b.lo)) wL wR (C128.zero, C128.zero) band.blocks with
        | none => simp [hsum] at hok
        | some heads =>
          rcases heads with ⟨headL, headR⟩
          simp only [hsum] at hok
          have hZero (p : Nat) : C128.Encloses C128.zero
              (BSN.headSumC (1 / 2 + I * (sfrac false p (2 ^ 80) : ℝ)) 1) := by
            simp only [BSN.headSumC, Ico_self, sum_empty]
            exact C128.zero_encloses
          have ⟨hL, hR⟩ := sumMidBlocksPair_encloses (acc := (C128.zero, C128.zero))
            hb.hBlocks hLoW hHiW hwL hwR (hZero b.lo) (hZero b.hi) hsum
          exact checkPairWithHeads_sound hb.hCtx hbsLen hbs hL hR hok
  · cases hok

theorem checkPageFast_sound {band : FastBand} (hb : band.Valid) {boxes : List Bracket}
    (hok : checkPageFast band boxes = true) : ∀ b ∈ boxes, HasZero b := by
  unfold checkPageFast at hok
  have hall := List.all_eq_true.mp hok
  have hbsLen : (bernTable128.take band.ctx.M).length = band.ctx.M := by
    rw [List.length_take, bernTable128_length, Nat.min_eq_left hb.hCtx.hM]
  have hbsGood : BernGood128 1 (bernTable128.take band.ctx.M) :=
    bernGood128_take bernTable128_good band.ctx.M
  intro b hmem
  exact checkBoxFast_sound hb hbsLen hbsGood (hall b hmem)

/-! ### Part 2: Drop-In 128-bit Downcast + Singleton-Collapsed Adapter for Existing `Hello094Packets`! -/

/-- A 128-bit block derived from v4's `SharedBand.BlockSpec`:
    - `singleton`: for `stop = first + 1` (covers all `n = 1..64`!), stores ONLY `c_0` — ZERO Kronecker dot product!
    - `poly`: for multi-frequency blocks (`n ≥ 65`), stores 128-bit Kronecker packed degree-48 coefficients! -/
inductive DowncastBlock where
  | oneTerm (first : Nat) (anchor : F128) (val : C128)
  | polyBlock (first stop : Nat) (anchor : F128) (re im : PackedVec128)
  deriving Repr

def DowncastBlock.anchor : DowncastBlock → F128
  | .oneTerm _ a _ => a
  | .polyBlock _ _ a _ _ => a

private def truncRad48 (len : Nat) : Nat :=
  (2 * len * Q + Nat.factorial 48 - 1) / Nat.factorial 48

private def scaleFxPow4 (k : Nat) (a : Fx) : F128 :=
  F128.ofFx244 ⟨a.c <<< (2 * k), a.r <<< (2 * k), a.m <<< (2 * k)⟩

private theorem scaleFxPow4_encloses {k : Nat} {a : Fx} {x : ℝ}
    (ha : a.Encloses (2 ^ 244) x) : (scaleFxPow4 k a).Encloses (x * (4 : ℝ) ^ k) := by
  apply F128.ofFx244_encloses
  refine ⟨?_, ?_⟩
  · have hpow : ((2 ^ (2 * k) : Nat) : ℝ) = (4 : ℝ) ^ k := by
      rw [pow_mul]; push_cast; norm_num
    have hshC : ((a.c <<< (2 * k) : Int) : ℝ) = (a.c : ℝ) * (4 : ℝ) ^ k := by
      rw [Int.shiftLeft_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_mul]; norm_num
    have hshR : ((a.r <<< (2 * k) : Nat) : ℝ) = (a.r : ℝ) * (4 : ℝ) ^ k := by
      rw [Nat.shiftLeft_eq, Nat.cast_mul, hpow]
    rw [hshC, hshR, mul_div_right_comm, ← sub_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ha.1 (by positivity)
  · simp only [Int.shiftLeft_eq, Nat.shiftLeft_eq, Int.natAbs_mul, Int.natAbs_pow]
    change a.c.natAbs * 2 ^ (2 * k) ≤ a.m * 2 ^ (2 * k) * 2 ^ 244
    calc a.c.natAbs * 2 ^ (2 * k) ≤ (a.m * 2 ^ 244) * 2 ^ (2 * k) := Nat.mul_le_mul_right _ ha.2
      _ = a.m * 2 ^ (2 * k) * 2 ^ 244 := by ring

private def mapScalePow4 (pick : Rect → Fx) : Nat → List Rect → List F128
  | _, [] => []
  | k, r :: rs => scaleFxPow4 k (pick r) :: mapScalePow4 pick (k + 1) rs

private theorem mapScalePow4_length (pick : Rect → Fx) (k : Nat) (rs : List Rect) :
    (mapScalePow4 pick k rs).length = rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [mapScalePow4, ih]

private theorem mapScalePow4_getD (pick : Rect → Fx) (k : Nat) (rs : List Rect) :
    ∀ i < rs.length, (mapScalePow4 pick k rs).getD i F128.zero = scaleFxPow4 (k + i) (pick rs[i]!) := by
  induction rs generalizing k with
  | nil => intro i hi; simp at hi
  | cons r rs ih =>
    intro i hi
    cases i with
    | zero => simp [mapScalePow4]
    | succ i =>
      simp only [mapScalePow4, List.getD_cons_succ, List.getElem!_cons_succ]
      rw [ih (k + 1) i (by simpa using hi)]
      congr 1; omega

def downcastSpec (s : BlockSpec) (a : Fx) : Option DowncastBlock :=
  let a128 := F128.ofFx244 a
  if s.stop == s.first + 1 then
    match s.values with
    | v :: _ => some (.oneTerm s.first a128 (F128.ofFx244 v.1, F128.ofFx244 v.2))
    | [] => none
  else
    let xs := mapScalePow4 Prod.fst 0 s.values
    let ys := mapScalePow4 Prod.snd 0 s.values
    if fits128 B128_BOUND xs && fits128 B128_BOUND ys then
      some (.polyBlock s.first s.stop a128
        (packVec128 B128_STRIDE B128_BOUND xs)
        (packVec128 B128_STRIDE B128_BOUND ys))
    else none

def downcastPrepare : List BlockSpec → List Fx → Option (List DowncastBlock)
  | [], [] => some []
  | s :: ss, a :: as => do
    let b ← downcastSpec s a
    let rest ← downcastPrepare ss as
    return b :: rest
  | _, _ => none

@[inline] def evalDowncastBlock (b : DowncastBlock) (rot : F128 × F128) (w : PackedW128) : C128 :=
  match b with
  | .oneTerm _ _ val => C128.mul (rot.1, rot.2.neg) val
  | .polyBlock first stop _ re im =>
    let poly : C128 :=
      (kronDot128 B128_STRIDE 48 B128_BOUND B128_BOUND re w,
       kronDot128 B128_STRIDE 48 B128_BOUND B128_BOUND im w)
    (C128.mul (rot.1, rot.2.neg) poly).addRad (truncRad48 (stop - first))

def downcastRot (b : DowncastBlock) (offL deltaLR : F128) :
    Option ((F128 × F128) × (F128 × F128)) :=
  match b with
  | .oneTerm 1 _ _ => some ((F128.ofInt 1, F128.zero), (F128.ofInt 1, F128.zero))
  | .oneTerm _ anchor _ => do
    let rL ← cosSin128 (anchor.mul offL)
    let rR ← deltaOrFull rL (anchor.mul deltaLR) (anchor.mul (offL.add deltaLR))
    return (rL, rR)
  | .polyBlock _ _ anchor _ _ => do
    let rL ← cosSin128 (anchor.mul offL)
    let rR ← deltaOrFull rL (anchor.mul deltaLR) (anchor.mul (offL.add deltaLR))
    return (rL, rR)

def sumDowncastPair (offL deltaLR : F128) (wL wR : PackedW128) (acc : C128 × C128) :
    List DowncastBlock → Option (C128 × C128)
  | [] => some acc
  | b :: rest => do
    let (rotL, rotR) ← downcastRot b offL deltaLR
    sumDowncastPair offL deltaLR wL wR
      (C128.add acc.1 (evalDowncastBlock b rotL wL), C128.add acc.2 (evalDowncastBlock b rotR wR)) rest

private theorem dyadic_workScale_eq : dyadic PackedBand.workScale = 2 ^ 244 := by decide

private theorem evalDowncastBlock_encloses {cn p : Nat} {s : BlockSpec} {a : Fx} {b : DowncastBlock}
    {off4 : F128} {w : PackedW128} {rot : F128 × F128}
    (hp : downcastSpec s a = some b)
    (hw : weightVec128 48 off4 = some w)
    (hoff : off4.Encloses ((sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80)) / 4))
    (hgood : PacketGood cn (2 ^ 80) PackedBand.workScale 48 s.first s.first (s.stop - s.first) s.values)
    (hf : 0 < s.first) (hs : s.first ≤ s.stop)
    (hsize : 64 * (s.stop - 1 - s.first) ≤ s.first)
    (hwidth : |sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80)| ≤ 64)
    (hcos : rot.1.Encloses (Real.cos (Real.log s.first * (sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80)))))
    (hsin : rot.2.Encloses (Real.sin (Real.log s.first * (sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80))))) :
    (evalDowncastBlock b rot w).Encloses
      (BSN.dirichletBlockValue (1 / 2 + I * (sfrac false p (2 ^ 80) : ℝ)) s.first (s.stop - s.first)) := by
  have hPhase : C128.Encloses (rot.1, rot.2.neg)
      (SharedBand.phase s.first (sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80))) := by
    have arg : -I * (Real.log s.first : ℂ) * (sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80) : ℝ) =
        ((-(Real.log s.first * (sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80))) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [SharedBand.phase, arg]
    constructor
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]; exact hcos
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]; exact F128.neg_encloses hsin
  unfold downcastSpec at hp
  dsimp only at hp
  split at hp
  · rename_i hone
    have hstop : s.stop = s.first + 1 := eq_of_beq hone
    cases hvs : s.values with
    | nil => simp [hvs] at hp
    | cons v vs =>
      simp only [hvs, Option.some.injEq] at hp
      subst b
      unfold evalDowncastBlock
      have hc0 := hgood.2 0 (by decide)
      simp only [hvs, List.getElem!_cons_zero, dyadic_workScale_eq, partialCoefficient,
        show s.stop - s.first = 1 by omega, pow_zero, mul_one] at hc0
      have hv128 : C128.Encloses (F128.ofFx244 v.1, F128.ofFx244 v.2)
          ((s.first : ℂ) ^ (-(1 / 2 + I * (sfrac false cn (2 ^ 80) : ℝ)))) := by
        have hsum1 : ∑ n ∈ Ico s.first (s.first + 1),
            (n : ℂ) ^ (-(1 / 2 + I * (sfrac false cn (2 ^ 80) : ℝ))) =
            (s.first : ℂ) ^ (-(1 / 2 + I * (sfrac false cn (2 ^ 80) : ℝ))) := by simp
        rw [hsum1] at hc0
        exact ⟨F128.ofFx244_encloses hc0.1, F128.ofFx244_encloses hc0.2⟩
      have hmul := C128.mul_encloses hPhase hv128
      convert hmul using 1
      unfold BSN.dirichletBlockValue
      rw [show s.stop - s.first = 1 by omega]
      simp only [Finset.sum_Ico_succ_top (Nat.le_refl s.first), Ico_self, sum_empty, zero_add]
      have nz : (s.first : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
      have lg : Complex.log (s.first : ℂ) = (Real.log s.first : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ s.first)]
      rw [SharedBand.phase, Complex.cpow_def_of_ne_zero nz, Complex.cpow_def_of_ne_zero nz, lg,
        ← Complex.exp_add]
      congr 1; push_cast; ring
  · split at hp
    · rename_i hfits
      simp only [Option.some.injEq] at hp
      subst b
      simp only [Bool.and_eq_true] at hfits
      let xs := mapScalePow4 Prod.fst 0 s.values
      let ys := mapScalePow4 Prod.snd 0 s.values
      let ws := weights128Aux off4 48 0 (F128.ofInt 1)
      obtain ⟨wl, wx⟩ := weights128Aux_spec hoff 48 0 (F128.ofInt 1) (by simpa using F128.ofInt_encloses 1)
      have hwf : fits128 B128_BOUND ws = true := by
        unfold weightVec128 at hw; dsimp only at hw
        split at hw
        · assumption
        · cases hw
      have hweq : packW128 B128_STRIDE B128_BOUND ws = w := by
        unfold weightVec128 at hw; dsimp only at hw
        change (if fits128 B128_BOUND ws = true then some (packW128 B128_STRIDE B128_BOUND ws) else none) = some w at hw
        rw [if_pos hwf] at hw
        exact Option.some.inj hw
      have hlast := Nat.add_sub_of_le hs
      have hcoeff (k : Nat) (hk : k < 48) :
          (scaleFxPow4 k s.values[k]!.1).Encloses ((coefficient (sfrac false cn (2 ^ 80)) s.first s.stop k).re * (4 : ℝ) ^ k) ∧
          (scaleFxPow4 k s.values[k]!.2).Encloses ((coefficient (sfrac false cn (2 ^ 80)) s.first s.stop k).im * (4 : ℝ) ^ k) := by
        have hg := hgood.2 k hk
        simp only [partialCoefficient, hlast, dyadic_workScale_eq] at hg
        exact ⟨scaleFxPow4_encloses hg.1, scaleFxPow4_encloses hg.2⟩
      have h4pow (x : ℝ) (k : Nat) : (4 : ℝ) ^ k * ((x / 4) ^ k / (k.factorial : ℝ)) = x ^ k / (k.factorial : ℝ) := by
        rw [div_pow, mul_div_assoc', mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ k ≠ 0)]
      have hRePoly : (kronDot128 B128_STRIDE 48 B128_BOUND B128_BOUND
          (packVec128 B128_STRIDE B128_BOUND xs) w).Encloses
          (∑ k ∈ range 48, (coefficient (sfrac false cn (2 ^ 80)) s.first s.stop k *
            ((sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80) : ℝ) : ℂ) ^ k / k.factorial).re) := by
        rw [← hweq]
        have hdot := kronDot128_encloses (by decide : 0 < 48) (by simp [mapScalePow4_length, hgood.1]) wl
          (b128_room 48 (by decide)) hfits.1 hwf
          (f := fun k => (coefficient (sfrac false cn (2 ^ 80)) s.first s.stop k).re * (4 : ℝ) ^ k)
          (g := fun k => ((sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80)) / 4) ^ k / k.factorial)
          (fun i hi => by
            have h1 : i < s.values.length := hgood.1.symm ▸ hi
            rw [mapScalePow4_getD Prod.fst 0 s.values i h1, zero_add]
            exact (hcoeff i hi).1)
          (fun i hi => by simpa [ws] using wx i hi)
        convert hdot using 1
        apply Finset.sum_congr rfl; intro k _
        rw [mul_assoc, h4pow]
        simp [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
          Complex.div_ofReal_re, Complex.mul_re, mul_div_assoc]
      have hImPoly : (kronDot128 B128_STRIDE 48 B128_BOUND B128_BOUND
          (packVec128 B128_STRIDE B128_BOUND ys) w).Encloses
          (∑ k ∈ range 48, (coefficient (sfrac false cn (2 ^ 80)) s.first s.stop k *
            ((sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80) : ℝ) : ℂ) ^ k / k.factorial).im) := by
        rw [← hweq]
        have hdot := kronDot128_encloses (by decide : 0 < 48) (by simp [mapScalePow4_length, hgood.1]) wl
          (b128_room 48 (by decide)) hfits.2 hwf
          (f := fun k => (coefficient (sfrac false cn (2 ^ 80)) s.first s.stop k).im * (4 : ℝ) ^ k)
          (g := fun k => ((sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80)) / 4) ^ k / k.factorial)
          (fun i hi => by
            have h1 : i < s.values.length := hgood.1.symm ▸ hi
            rw [mapScalePow4_getD Prod.snd 0 s.values i h1, zero_add]
            exact (hcoeff i hi).2)
          (fun i hi => by simpa [ws] using wx i hi)
        convert hdot using 1
        apply Finset.sum_congr rfl; intro k _
        rw [mul_assoc, h4pow]
        simp [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
          Complex.div_ofReal_im, Complex.mul_im, mul_div_assoc]
      have hPoly : C128.Encloses
          (kronDot128 B128_STRIDE 48 B128_BOUND B128_BOUND (packVec128 B128_STRIDE B128_BOUND xs) w,
           kronDot128 B128_STRIDE 48 B128_BOUND B128_BOUND (packVec128 B128_STRIDE B128_BOUND ys) w)
          (∑ k ∈ range 48, coefficient (sfrac false cn (2 ^ 80)) s.first s.stop k *
            ((sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80) : ℝ) : ℂ) ^ k / k.factorial) :=
        ⟨by simpa [Complex.re_sum] using hRePoly, by simpa [Complex.im_sum] using hImPoly⟩
      have hVal := C128.mul_encloses hPhase hPoly
      have herr := SharedBand.error (sfrac false cn (2 ^ 80))
        (sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80)) 1 s.first s.stop 48 hf
        (fun n hn => unit_spread s.first s.stop n _ hf hn hsize hwidth) (by norm_num)
      rw [show (sfrac false cn (2 ^ 80) : ℂ) + ((sfrac false p (2 ^ 80) - sfrac false cn (2 ^ 80) : ℝ) : ℂ) =
          (sfrac false p (2 ^ 80) : ℂ) by push_cast; ring] at herr
      have hradB : DirichletInterpolation.radius 1 48 ≤ 2 / ((48 : Nat).factorial : ℝ) := by
        unfold DirichletInterpolation.radius
        rw [one_pow, mul_comm, show (2 : ℝ) / ((48 : Nat).factorial : ℝ) = 2 * (1 / ((48 : Nat).factorial : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hbudget : ((s.stop - s.first : Nat) : ℝ) * DirichletInterpolation.radius 1 48 ≤
          (truncRad48 (s.stop - s.first) : ℝ) / (Q : Nat) := by
        have hfpos : (0 : ℝ) < ((48 : Nat).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 48
        have hqpos : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
        calc ((s.stop - s.first : Nat) : ℝ) * DirichletInterpolation.radius 1 48
            ≤ ((s.stop - s.first : Nat) : ℝ) * (2 / ((48 : Nat).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hradB (Nat.cast_nonneg _)
          _ = (2 * ((s.stop - s.first : Nat) : ℝ)) / ((48 : Nat).factorial : ℝ) := by ring
          _ ≤ (truncRad48 (s.stop - s.first) : ℝ) / (Q : Nat) := by
            rw [div_le_div_iff₀ hfpos hqpos]
            have hNat : 2 * (s.stop - s.first) * Q ≤ truncRad48 (s.stop - s.first) * (48 : Nat).factorial :=
              Fx.le_ceilDiv_mul (2 * (s.stop - s.first) * Q) (Nat.factorial_pos 48)
            have hR : ((2 * (s.stop - s.first) * Q : Nat) : ℝ) ≤
                ((truncRad48 (s.stop - s.first) * (48 : Nat).factorial : Nat) : ℝ) := by exact_mod_cast hNat
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using hR
      unfold evalDowncastBlock BSN.dirichletBlockValue
      rw [hlast]
      constructor
      · exact F128.encloses_of_abs_le hVal.1 ((Complex.abs_re_le_norm _).trans herr) hbudget
      · exact F128.encloses_of_abs_le hVal.2 ((Complex.abs_im_le_norm _).trans herr) hbudget
    · cases hp

theorem sumDowncastPair_encloses {cn lo hi n last : Nat} {ss : List BlockSpec} {as : List Fx}
    {ds : List DowncastBlock} {wL wR : PackedW128} {acc res : C128 × C128}
    (good : BlocksGood cn (2 ^ 80) PackedBand.workScale 48 n last ss)
    (logs : bandAnchors PackedBand.workScale ss = some as)
    (prepped : downcastPrepare ss as = some ds)
    (narrowL : |sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)| ≤ 64)
    (narrowR : |sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)| ≤ 64)
    (hwL : weightVec128 48 (((F128.ofQ80 lo).sub (F128.ofQ80 cn)).divPow2 2) = some wL)
    (hwR : weightVec128 48 (((F128.ofQ80 hi).sub (F128.ofQ80 cn)).divPow2 2) = some wR)
    (haccL : C128.Encloses acc.1 (BSN.headSumC (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) n))
    (haccR : C128.Encloses acc.2 (BSN.headSumC (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) n))
    (h : sumDowncastPair ((F128.ofQ80 lo).sub (F128.ofQ80 cn))
           ((F128.ofQ80 hi).sub (F128.ofQ80 lo)) wL wR acc ds = some res) :
    C128.Encloses res.1 (BSN.headSumC (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) last) ∧
    C128.Encloses res.2 (BSN.headSumC (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) last) := by
  induction ss generalizing n as ds acc with
  | nil =>
    simp only [bandAnchors, Option.some.injEq] at logs; subst as
    simp only [downcastPrepare, Option.some.injEq] at prepped; subst ds
    simp only [sumDowncastPair, Option.some.injEq] at h; subst res
    change n = last at good; subst good
    exact ⟨haccL, haccR⟩
  | cons s ss ih =>
    obtain ⟨seam, pos, hle, size, coeffs, restGood⟩ := good
    subst n
    obtain ⟨a, ha, as', hrest, rfl⟩ := by
      simpa only [bandAnchors, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using logs
    obtain ⟨d, hd, ds', hp, rfl⟩ := by
      simpa only [downcastPrepare, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using prepped
    have ha' : (F128.ofFx244 a).Encloses (Real.log s.first) := by
      obtain ⟨e, he, hfx⟩ := Option.bind_eq_some_iff.mp ha
      have hfx' := Fx.ofEncl_encloses (dyadic_pos PackedBand.workScale) (logNat_encloses he) hfx
      rw [dyadic_workScale_eq] at hfx'
      exact F128.ofFx244_encloses hfx'
    have hanchorEq : d.anchor = F128.ofFx244 a := by
      unfold downcastSpec at hd; dsimp only at hd
      split at hd
      · cases hvs : s.values <;> simp [hvs] at hd; rw [← hd]; rfl
      · split at hd <;> simp at hd; rw [← hd]; rfl
    have hFirstOne : ∀ (an : F128) (v : C128), d = .oneTerm 1 an v → s.first = 1 := by
      intro an v heq
      unfold downcastSpec at hd; dsimp only at hd
      split at hd
      · cases hvs : s.values <;> simp [hvs] at hd
        rw [← hd] at heq; injection heq
      · split at hd <;> simp at hd
        rw [← hd] at heq; cases heq
    simp only [sumDowncastPair, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨rotL, rotR⟩, hrot, hnext⟩ := h
    have hoffL : ((F128.ofQ80 lo).sub (F128.ofQ80 cn)).Encloses
        (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)) :=
      F128.sub_encloses (F128.ofQ80_encloses lo) (F128.ofQ80_encloses cn)
    have hdeltaLR : ((F128.ofQ80 hi).sub (F128.ofQ80 lo)).Encloses
        (sfrac false hi (2 ^ 80) - sfrac false lo (2 ^ 80)) :=
      F128.sub_encloses (F128.ofQ80_encloses hi) (F128.ofQ80_encloses lo)
    have hrotOk : (rotL.1.Encloses (Real.cos (Real.log s.first * (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)))) ∧
        rotL.2.Encloses (Real.sin (Real.log s.first * (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80))))) ∧
        (rotR.1.Encloses (Real.cos (Real.log s.first * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)))) ∧
        rotR.2.Encloses (Real.sin (Real.log s.first * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80))))) := by
      have hgen : ∀ (an : F128), an = F128.ofFx244 a →
          (do
            let rL ← cosSin128 (an.mul ((F128.ofQ80 lo).sub (F128.ofQ80 cn)))
            let rR ← deltaOrFull rL
              (an.mul ((F128.ofQ80 hi).sub (F128.ofQ80 lo)))
              (an.mul (((F128.ofQ80 lo).sub (F128.ofQ80 cn)).add ((F128.ofQ80 hi).sub (F128.ofQ80 lo))))
            return (rL, rR)) = some (rotL, rotR) →
          (rotL.1.Encloses (Real.cos (Real.log s.first * (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)))) ∧
           rotL.2.Encloses (Real.sin (Real.log s.first * (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80))))) ∧
          (rotR.1.Encloses (Real.cos (Real.log s.first * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)))) ∧
           rotR.2.Encloses (Real.sin (Real.log s.first * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80))))) := by
        intro an han hg
        subst han
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rL, hrL, rR, hrR, rfl, rfl⟩ := hg
        have hrLE := cosSin128_encloses (F128.mul_encloses ha' hoffL) hrL
        refine ⟨hrLE, ?_⟩
        have hsum : (((F128.ofQ80 lo).sub (F128.ofQ80 cn)).add ((F128.ofQ80 hi).sub (F128.ofQ80 lo))).Encloses
            (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)) := by
          convert F128.add_encloses hoffL hdeltaLR using 1; ring
        have harg : Real.log s.first * (sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)) +
            Real.log s.first * (sfrac false hi (2 ^ 80) - sfrac false lo (2 ^ 80)) =
            Real.log s.first * (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)) := by ring
        have hr := deltaOrFull_encloses hrLE (F128.mul_encloses ha' hdeltaLR)
          (harg ▸ F128.mul_encloses ha' hsum) hrR
        rwa [harg] at hr
      cases hdCase : d with
      | oneTerm k an v =>
        have han : an = F128.ofFx244 a := by rw [← hanchorEq, hdCase]; rfl
        cases k with
        | zero => rw [hdCase] at hrot; exact hgen an han (by simpa [downcastRot] using hrot)
        | succ k' =>
          cases k' with
          | zero =>
            rw [hdCase] at hrot
            simp only [downcastRot, Option.some.injEq, Prod.mk.injEq] at hrot
            rcases hrot with ⟨rfl, rfl⟩
            have hs1 := hFirstOne an v hdCase
            rw [hs1]
            have h1E : (F128.ofInt 1).Encloses (1 : ℝ) := by simpa using F128.ofInt_encloses 1
            simp [h1E, F128.zero_encloses]
          | succ _ => rw [hdCase] at hrot; exact hgen an han (by simpa [downcastRot] using hrot)
      | polyBlock _ _ an _ _ =>
        have han : an = F128.ofFx244 a := by rw [← hanchorEq, hdCase]; rfl
        rw [hdCase] at hrot; exact hgen an han (by simpa [downcastRot] using hrot)
    have hoffR : ((F128.ofQ80 hi).sub (F128.ofQ80 cn)).Encloses
        (sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)) :=
      F128.sub_encloses (F128.ofQ80_encloses hi) (F128.ofQ80_encloses cn)
    have hoffL4 : (((F128.ofQ80 lo).sub (F128.ofQ80 cn)).divPow2 2).Encloses
        ((sfrac false lo (2 ^ 80) - sfrac false cn (2 ^ 80)) / 4) := by
      convert F128.divPow2_encloses 2 hoffL using 1
    have hoffR4 : (((F128.ofQ80 hi).sub (F128.ofQ80 cn)).divPow2 2).Encloses
        ((sfrac false hi (2 ^ 80) - sfrac false cn (2 ^ 80)) / 4) := by
      convert F128.divPow2_encloses 2 hoffR using 1
    have hblkL := evalDowncastBlock_encloses hd hwL hoffL4 coeffs pos hle size narrowL hrotOk.1.1 hrotOk.1.2
    have hblkR := evalDowncastBlock_encloses hd hwR hoffR4 coeffs pos hle size narrowR hrotOk.2.1 hrotOk.2.2
    have haccL' : C128.Encloses (C128.add acc.1 (evalDowncastBlock d rotL wL))
        (BSN.headSumC (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) s.stop) := by
      rw [BSN.head_add_block _ s.first (s.stop - s.first) s.stop (Nat.ble_eq.mpr pos)
        (Nat.beq_eq.mpr (Nat.add_sub_of_le hle))]
      exact C128.add_encloses haccL hblkL
    have haccR' : C128.Encloses (C128.add acc.2 (evalDowncastBlock d rotR wR))
        (BSN.headSumC (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) s.stop) := by
      rw [BSN.head_add_block _ s.first (s.stop - s.first) s.stop (Nat.ble_eq.mpr pos)
        (Nat.beq_eq.mpr (Nat.add_sub_of_le hle))]
      exact C128.add_encloses haccR hblkR
    exact ih (acc := (C128.add acc.1 (evalDowncastBlock d rotL wL), C128.add acc.2 (evalDowncastBlock d rotR wR)))
      restGood hrest hp haccL' haccR' hnext

structure DowncastBand where
  cn : Nat
  blocks : List DowncastBlock
  ctx : TailCtx
  deriving Repr

structure DowncastBand.Valid (band : DowncastBand) : Prop where
  hCtx : band.ctx.Valid
  hData : ∃ (ss : List BlockSpec) (as : List Fx),
    BlocksGood band.cn (2 ^ 80) PackedBand.workScale 48 1 band.ctx.N ss ∧
    bandAnchors PackedBand.workScale ss = some as ∧
    downcastPrepare ss as = some band.blocks

def checkBoxDowncast (band : DowncastBand) (bs : List F128) (b : Bracket) : Bool :=
  let maxD := 64 * 2 ^ 80
  if Nat.ble b.lo (band.cn + maxD) && Nat.ble band.cn (b.lo + maxD) &&
     Nat.ble b.hi (band.cn + maxD) && Nat.ble band.cn (b.hi + maxD) then
    let offL := (F128.ofQ80 b.lo).sub (F128.ofQ80 band.cn)
    let offR := (F128.ofQ80 b.hi).sub (F128.ofQ80 band.cn)
    let deltaLR := (F128.ofQ80 b.hi).sub (F128.ofQ80 b.lo)
    match weightVec128 48 (offL.divPow2 2), weightVec128 48 (offR.divPow2 2) with
    | some wL, some wR =>
      match sumDowncastPair offL deltaLR wL wR (C128.zero, C128.zero) band.blocks with
      | some (headL, headR) => checkPairWithHeads band.ctx bs b.lo b.hi headL headR
      | none => false
    | _, _ => false
  else false

def checkPageDowncast (band : DowncastBand) (boxes : List Bracket) : Bool :=
  let bs := bernTable128.take band.ctx.M
  boxes.all (checkBoxDowncast band bs)

/-- Multi-band page checker: selects the first band matching each box! -/
def checkPageMultiDowncast (bands : List DowncastBand) (boxes : List Bracket) : Bool :=
  boxes.all fun b => bands.any fun band =>
    checkBoxDowncast band (bernTable128.take band.ctx.M) b

theorem checkBoxDowncast_sound {band : DowncastBand} (hb : band.Valid) {bs : List F128}
    (hbsLen : bs.length = band.ctx.M) (hbs : BernGood128 1 bs) {b : Bracket}
    (hok : checkBoxDowncast band bs b = true) : HasZero b := by
  unfold checkBoxDowncast at hok
  dsimp only at hok
  split at hok
  · rename_i hw
    simp only [Bool.and_eq_true] at hw
    have h64 : sfrac false (64 * 2 ^ 80) (2 ^ 80) = (64 : ℝ) := by
      norm_num [sfrac_false_div]
    have hLoW : |sfrac false b.lo (2 ^ 80) - sfrac false band.cn (2 ^ 80)| ≤ 64 := by
      rw [← h64]; exact q80_width_of_nat (Nat.le_of_ble_eq_true hw.1.1.1) (Nat.le_of_ble_eq_true hw.1.1.2)
    have hHiW : |sfrac false b.hi (2 ^ 80) - sfrac false band.cn (2 ^ 80)| ≤ 64 := by
      rw [← h64]; exact q80_width_of_nat (Nat.le_of_ble_eq_true hw.1.2) (Nat.le_of_ble_eq_true hw.2)
    cases hwL : weightVec128 48 (((F128.ofQ80 b.lo).sub (F128.ofQ80 band.cn)).divPow2 2) with
    | none => simp [hwL] at hok
    | some wL =>
      cases hwR : weightVec128 48 (((F128.ofQ80 b.hi).sub (F128.ofQ80 band.cn)).divPow2 2) with
      | none => simp [hwL, hwR] at hok
      | some wR =>
        simp only [hwL, hwR] at hok
        cases hsum : sumDowncastPair ((F128.ofQ80 b.lo).sub (F128.ofQ80 band.cn))
            ((F128.ofQ80 b.hi).sub (F128.ofQ80 b.lo)) wL wR (C128.zero, C128.zero) band.blocks with
        | none => simp [hsum] at hok
        | some heads =>
          rcases heads with ⟨headL, headR⟩
          simp only [hsum] at hok
          have hZero (p : Nat) : C128.Encloses C128.zero
              (BSN.headSumC (1 / 2 + I * (sfrac false p (2 ^ 80) : ℝ)) 1) := by
            simp only [BSN.headSumC, Ico_self, sum_empty]
            exact C128.zero_encloses
          obtain ⟨ss, as, hGood, hLogs, hPrep⟩ := hb.hData
          have ⟨hL, hR⟩ := sumDowncastPair_encloses (acc := (C128.zero, C128.zero))
            hGood hLogs hPrep hLoW hHiW hwL hwR (hZero b.lo) (hZero b.hi) hsum
          exact checkPairWithHeads_sound hb.hCtx hbsLen hbs hL hR hok
  · cases hok

theorem checkPageMultiDowncast_sound {bands : List DowncastBand}
    (hb : ∀ band ∈ bands, band.Valid) {boxes : List Bracket}
    (hok : checkPageMultiDowncast bands boxes = true) : ∀ b ∈ boxes, HasZero b := by
  unfold checkPageMultiDowncast at hok
  have hall := List.all_eq_true.mp hok
  intro b hmem
  obtain ⟨band, hbandMem, hcheck⟩ := List.any_eq_true.mp (hall b hmem)
  have hbv := hb band hbandMem
  have hbsLen : (bernTable128.take band.ctx.M).length = band.ctx.M := by
    rw [List.length_take, bernTable128_length, Nat.min_eq_left hbv.hCtx.hM]
  exact checkBoxDowncast_sound hbv hbsLen (bernGood128_take bernTable128_good band.ctx.M) hcheck

end Buthe.StageTwo.Opt
