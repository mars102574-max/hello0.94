import Opt.OSFFTWithOAIRH

/-!
# Stage 2 OS-FFT Coarse Brackets → Refined Q80 `ZeroBox` (`ValidZeroList` & `SliceZeroEvidence`)

Bridges fast pure-`Init` OS-FFT zero localization (`OSKernel.OSWindowCert`, coarse width `~h`)
into `Buthe.Spec.ValidZeroList` (width `≤ 2⁻⁶⁴`) and `Buthe.SliceZeroEvidence`:
1. **`checkQ80NestedInOS`**: pure-`Nat` exact rational checker verifying that a list of Q80
   brackets `boxes` lies strictly inside the corresponding OS-FFT sign-change intervals
   `(gridPoint cert p.1, gridPoint cert p.2)` produced by `checkOSWindow cert = true`.
2. **`checkQ80NestedInOS_sound`**: proves strict 1-to-1 nesting and inherited pairwise separation.
3. **`refineOSFFT_to_certified` & `refineOSFFT_to_sliceEvidence_with_OAI_RH`**: combines
   - a verified OS-FFT window (`checkOSWindow cert = true`),
   - nested Q80 refined brackets (`checkQ80NestedInOS`, `checkBrackets`, `HasZero` from `FewBand`),
   - a Turing upper bound (`ZetaWindow.count lo hi ≤ boxes.length` from `FastRS`),
   - and OpenAI Family 384 (`OAIRHBridge.criticalLineOn_of_OAI_RH`),
   to produce `ZetaWindow.Certified lo hi`, `Buthe.ValidZeroList lo hi`, and
   `Buthe.SliceZeroEvidence hi tailHeight` for arbitrary `tailHeight ≥ hi`.
4. **Concrete End-to-End Instantiation on `(1146, 1165]`**:
   Verifies by `decide +kernel` that all 16 Q80 refined brackets (`width = 2⁻⁸⁰ ≤ 2⁻⁶⁴`) of
   `AdjacentQ80Union` nest strictly inside the first 16 coarse OS-FFT intervals of
   `BenchOSFFT_1146.cert` (covering `[1146, 1165]` exactly), and glues them onto `Prefix1184`
   + OpenAI Family 384 to produce `Buthe.SliceZeroEvidence 1165 31500000000`.

### High-`T` Precision Architecture Note (`T = 10⁶ .. 3.15 × 10¹⁰`)
- `Buthe.Spec.ValidZeroList` enforces `b.upper - b.lower ≤ 2⁻⁶⁴` (easily satisfied by 4-block
  `FewBand` EM at low/mid heights, or higher-order RS `C₀..C₄` + Whittaker–Shannon 32-pt sinc
  refinement at `T ≥ 10⁸`).
- By contrast, the final target theorem `Buthe.PsiBoundOn 11 (10^19)` has NO `2⁻⁶⁴` requirement:
  under Full RH (Family 384), width `≤ 2⁻²⁰` (`9.5 × 10⁻⁷`) across all `107 B` zeros up to
  `3.15 × 10¹⁰` incurs total `PsiBoundOn` error `< 3.31 × 10⁻³` (see `Opt/FullRHAnalytic.lean`).

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.OSFFTRefineQ80

open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.Opt.OAIRHBridge Buthe.Opt.OSFFTWithOAIRH
open Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.AdjacentOSFFTUnion

set_option maxRecDepth 262144

/-! ### 1. Pure-`Nat` Strict Nesting Verifier: Q80 Brackets Inside OS-FFT Coarse Intervals -/

/-- Exact integer check that Q80 bracket `b = [b.lo/2^80, b.hi/2^80]` sits strictly inside the
    OS-FFT coarse interval `(gridPoint cert p.1, gridPoint cert p.2)` (for `cert.tShift ≤ 80`). -/
@[inline] def bracketInOSPair (cert : OSWindowCert) (p : Nat × Nat) (b : Bracket) : Bool :=
  let sh := Nat.sub 80 cert.tShift
  let osLo80 := Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.1 cert.hNum)) sh
  let osHi80 := Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.2 cert.hNum)) sh
  Nat.blt osLo80 b.lo && Nat.ble b.lo b.hi && Nat.blt b.hi osHi80

/-- Check 1-to-1 strict nesting of refined Q80 brackets `boxes` inside OS-FFT coarse intervals `pairs`. -/
def checkQ80NestedInOS (cert : OSWindowCert) : List (Nat × Nat) → List Bracket → Bool
  | [], [] => true
  | p :: ps, b :: bs => bracketInOSPair cert p b && checkQ80NestedInOS cert ps bs
  | _, _ => false

private theorem bracketInOSPair_sound {cert : OSWindowCert} {p : Nat × Nat} {b : Bracket}
    (hShift : cert.tShift ≤ 80) (h : bracketInOSPair cert p b = true) :
    gridPoint cert p.1 < (q80 b.lo : ℝ) ∧
    (q80 b.lo : ℝ) ≤ (q80 b.hi : ℝ) ∧
    (q80 b.hi : ℝ) < gridPoint cert p.2 := by
  unfold bracketInOSPair at h
  simp only [Bool.and_eq_true] at h
  have h1 : Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.1 cert.hNum)) (Nat.sub 80 cert.tShift) < b.lo :=
    Nat.blt_eq.mp h.1.1
  have h2 : b.lo ≤ b.hi := Nat.le_of_ble_eq_true h.1.2
  have h3 : b.hi < Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.2 cert.hNum)) (Nat.sub 80 cert.tShift) :=
    Nat.blt_eq.mp h.2
  have hQ80Pos : (0 : ℝ) < ((2 ^ 80 : Nat) : ℝ) := by positivity
  have hQshPos : (0 : ℝ) < ((2 ^ (80 - cert.tShift) : Nat) : ℝ) := by positivity
  have hPowEq : ((2 ^ 80 : Nat) : ℝ) = ((2 ^ cert.tShift : Nat) : ℝ) * ((2 ^ (80 - cert.tShift) : Nat) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, show cert.tShift + (80 - cert.tShift) = 80 by omega]
  have hGridEq : ∀ m : Nat, gridPoint cert m =
      ((Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul m cert.hNum)) (Nat.sub 80 cert.tShift) : Nat) : ℝ) /
        ((2 ^ 80 : Nat) : ℝ) := by
    intro m
    unfold gridPoint
    rw [nat_shiftLeft_mul, nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_mul, hPowEq,
      mul_div_mul_right _ _ hQshPos.ne']
  have hq80Eq : ∀ n : Nat, (q80 n : ℝ) = (n : ℝ) / ((2 ^ 80 : Nat) : ℝ) := by
    intro n; unfold q80; push_cast; norm_num
  rw [hGridEq p.1, hGridEq p.2, hq80Eq b.lo, hq80Eq b.hi]
  refine ⟨div_lt_div_of_pos_right (by exact_mod_cast h1) hQ80Pos,
    div_le_div_of_nonneg_right (by exact_mod_cast h2) hQ80Pos.le,
    div_lt_div_of_pos_right (by exact_mod_cast h3) hQ80Pos⟩

/-- Soundness of `checkQ80NestedInOS`: every refined Q80 bracket lies strictly inside its paired
    OS-FFT coarse zero interval (1-to-1 bijection). -/
theorem checkQ80NestedInOS_sound {cert : OSWindowCert} (hShift : cert.tShift ≤ 80) :
    ∀ (pairs : List (Nat × Nat)) (boxes : List Bracket),
      checkQ80NestedInOS cert pairs boxes = true →
      pairs.length = boxes.length ∧
      ∀ (i : Nat) (hp : i < pairs.length) (hb : i < boxes.length),
        gridPoint cert pairs[i].1 < (q80 boxes[i].lo : ℝ) ∧
        (q80 boxes[i].lo : ℝ) ≤ (q80 boxes[i].hi : ℝ) ∧
        (q80 boxes[i].hi : ℝ) < gridPoint cert pairs[i].2
  | [], [], _ => ⟨rfl, fun _ hp _ => by simp at hp⟩
  | [], _ :: _, h => by simp [checkQ80NestedInOS] at h
  | _ :: _, [], h => by simp [checkQ80NestedInOS] at h
  | p :: ps, b :: bs, h => by
    unfold checkQ80NestedInOS at h
    simp only [Bool.and_eq_true] at h
    have hHead := bracketInOSPair_sound hShift h.1
    have ⟨hlen, hTail⟩ := checkQ80NestedInOS_sound hShift ps bs h.2
    refine ⟨by simp [hlen], fun i hp hb => ?_⟩
    cases i with
    | zero => exact hHead
    | succ j => exact hTail j (by simp at hp; omega) (by simp at hb; omega)

/-! ### 2. General OS-FFT → Q80 `ValidZeroList` & `SliceZeroEvidence` Bridge -/

/-- Lift a verified OS-FFT window (`checkOSWindow cert = true`) refined by nested Q80 brackets
    `boxes` (`FewBand` `HasZero`) + a Turing count upper bound into `ZetaWindow.Certified lo hi`,
    simultaneously witnessing strict 1-to-1 nesting inside the OS-FFT intervals. -/
theorem refineOSFFT_to_certified {lo hi : ℕ} {cert : OSWindowCert}
    {pairsSub : List (Nat × Nat)} {boxes : List Bracket}
    (hLoHi : (lo : ℝ) ≤ (hi : ℝ))
    (hShift : cert.tShift ≤ 80)
    (hValid : cert.Valid)
    (hOS : checkOSWindow cert = true)
    (hSub : ∀ p ∈ pairsSub, p ∈ adjacentPairs cert.sampleIdxs)
    (hNested : checkQ80NestedInOS cert pairsSub boxes = true)
    (hGeom : checkBrackets (lo * 2 ^ 80) (hi * 2 ^ 80) boxes = true)
    (hFound : ∀ b ∈ boxes, HasZero b)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ boxes.length) :
    ZetaWindow.Certified (lo : ℝ) (hi : ℝ) (boxes.map simpleBox) ∧
    pairsSub.length = boxes.length ∧
    (∀ (i : Nat) (hp : i < pairsSub.length) (hb : i < boxes.length),
      gridPoint cert pairsSub[i].1 < (q80 boxes[i].lo : ℝ) ∧
      (q80 boxes[i].hi : ℝ) < gridPoint cert pairsSub[i].2 ∧
      ∃ t : ℝ, gridPoint cert pairsSub[i].1 < t ∧ t < gridPoint cert pairsSub[i].2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0) := by
  have ⟨_, hZeros⟩ := checkOSWindow_zeros hValid hOS
  have ⟨hlen, hNest⟩ := checkQ80NestedInOS_sound hShift pairsSub boxes hNested
  have hQ80Eq : ∀ n : ℕ, (q80 (n * 2 ^ 80) : ℝ) = (n : ℝ) := by
    intro n; unfold q80
    have hq : ((n * 2 ^ 80 : ℕ) : ℚ) / (2 ^ 80 : ℚ) = (n : ℚ) := by
      push_cast; exact mul_div_cancel_right₀ _ (by positivity)
    rw [hq]; simp
  have hCert : ZetaWindow.Certified (lo : ℝ) (hi : ℝ) (boxes.map simpleBox) := by
    apply ZetaWindow.certified (left := lo * 2 ^ 80) (right := hi * 2 ^ 80) hLoHi
    · exact (hQ80Eq lo).ge
    · exact (hQ80Eq hi).le
    · exact hGeom
    · exact hFound
    · exact hCount
  refine ⟨hCert, hlen, fun i hp hb => ?_⟩
  have hn := hNest i hp hb
  have hz := hZeros pairsSub[i] (hSub _ (List.getElem_mem hp))
  exact ⟨hn.1, hn.2.2, hz⟩

/-- Glue a prefix `Certified 0 lo prefixBoxes` with an OS-FFT-refined Q80 window `(lo, hi]`
    and discharge `tailOnLine : CriticalLineOn hi tailHeight` in O(1) via OpenAI Family 384. -/
def refineOSFFT_to_sliceEvidence_with_OAI_RH {lo hi tailHeight : ℕ}
    {prefixBoxes : List ZeroBox} {boxes : List Bracket}
    (hPrefix : ZetaWindow.Certified 0 (lo : ℝ) prefixBoxes)
    (hRefined : ZetaWindow.Certified (lo : ℝ) (hi : ℝ) (boxes.map simpleBox))
    (hOrd : hi ≤ tailHeight) :
    Buthe.SliceZeroEvidence hi tailHeight :=
  sliceEvidence_append_anyTail_with_OAI_RH hPrefix hRefined hOrd

/-! ### 3. Concrete End-to-End Refinement on `(1146, 1165]` (`BenchOSFFT_1146` → `Q80` → `SliceZeroEvidence`) -/

/-- The first 16 OS-FFT coarse sign-change intervals of `BenchOSFFT_1146.cert` (covering `[1146, 1165]`). -/
def osPairs_1146_1165 : List (Nat × Nat) :=
  (adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).take 16

/-- The 16 refined Q80 brackets (`width = 2⁻⁸⁰ ≤ 2⁻⁶⁴`) on `(1146, 1165]`. -/
def q80Boxes_1146_1165 : List Bracket :=
  AdjacentQ80Union.boxes1 ++ AdjacentQ80Union.boxes2

private theorem nested_1146_1165_ok :
    checkQ80NestedInOS BenchOSFFT_1146.cert osPairs_1146_1165 q80Boxes_1146_1165 = true := by
  decide +kernel

private theorem geom_1146_1165_ok :
    checkBrackets (1146 * 2 ^ 80) (1165 * 2 ^ 80) q80Boxes_1146_1165 = true := by
  decide +kernel

private theorem found_1146_1165 : ∀ b ∈ q80Boxes_1146_1165, HasZero b := by
  intro b hb
  rcases List.mem_append.mp hb with h1 | h2
  · exact AdjacentQ80Union.found1 b h1
  · exact AdjacentQ80Union.found2 b h2

private theorem count_1146_1165 : ZetaWindow.count 1146 1165 ≤ q80Boxes_1146_1165.length := by
  have hlen : q80Boxes_1146_1165.length = 16 := by decide +kernel
  rw [hlen]
  exact ZetaWindow.window_bound (by norm_num) (by norm_num)
    AdjacentQ80Union.prefix_lower_1146 AdjacentQ80Union.prefix_upper_1165

/-- Concrete end-to-end OS-FFT → Q80 refinement theorem on `(1146, 1165]`:
    all 16 coarse OS-FFT zeros of `BenchOSFFT_1146` are refined to `≤ 2⁻⁸⁰ ≤ 2⁻⁶⁴` Q80 boxes
    and certified as a complete `ZetaWindow.Certified 1146 1165` (`ValidZeroList 1146 1165`). -/
theorem osfft_refined_1146_1165 :
    ZetaWindow.Certified 1146 1165 (q80Boxes_1146_1165.map simpleBox) ∧
    osPairs_1146_1165.length = q80Boxes_1146_1165.length ∧
    (∀ (i : Nat) (hp : i < osPairs_1146_1165.length) (hb : i < q80Boxes_1146_1165.length),
      gridPoint BenchOSFFT_1146.cert osPairs_1146_1165[i].1 < (q80 q80Boxes_1146_1165[i].lo : ℝ) ∧
      (q80 q80Boxes_1146_1165[i].hi : ℝ) < gridPoint BenchOSFFT_1146.cert osPairs_1146_1165[i].2 ∧
      ∃ t : ℝ, gridPoint BenchOSFFT_1146.cert osPairs_1146_1165[i].1 < t ∧
        t < gridPoint BenchOSFFT_1146.cert osPairs_1146_1165[i].2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0) :=
  refineOSFFT_to_certified (lo := 1146) (hi := 1165) (by norm_num) (by decide)
    AdjacentOSFFTUnion.valid_1146 BenchOSFFT_1146.ok
    (fun _ => List.mem_of_mem_take)
    nested_1146_1165_ok geom_1146_1165_ok found_1146_1165 count_1146_1165

/-- Concrete `Buthe.ValidZeroList 1146 1165` produced via the OS-FFT → Q80 refinement bridge. -/
theorem osfft_refined_validZeroList_1146_1165 :
    Buthe.ValidZeroList 1146 1165 (q80Boxes_1146_1165.map simpleBox) :=
  osfft_refined_1146_1165.1.valid_zero_list

/-- Concrete `Buthe.SliceZeroEvidence 1165 31500000000` combining `Prefix1184` on `(0, 1146]`,
    OS-FFT → Q80 refined boxes on `(1146, 1165]`, and O(1) OpenAI Family 384 RH tail up to `3.15 × 10¹⁰`. -/
def osfft_refined_sliceEvidence_1165_31500M : Buthe.SliceZeroEvidence 1165 31500000000 :=
  refineOSFFT_to_sliceEvidence_with_OAI_RH certified_0_1146 osfft_refined_1146_1165.1 (by decide)

#print axioms osfft_refined_1146_1165
#print axioms osfft_refined_validZeroList_1146_1165
#print axioms osfft_refined_sliceEvidence_1165_31500M

end Buthe.Opt.OSFFTRefineQ80
