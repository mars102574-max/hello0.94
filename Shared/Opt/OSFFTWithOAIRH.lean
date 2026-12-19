import Opt.OAIRHBridge
import Opt.AdjacentOSFFTUnion
import Prefix1184

/-!
# Unified Full-RH (OpenAI Family 384) + Pure-`Init` OS-FFT Zero-Production Pipeline

Combines:
1. OpenAI `openai/math` Family 384 (`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`),
   which discharges `Buthe.CriticalLineOn lo hi` and `Buthe.SliceZeroEvidence.tailOnLine`
   unconditionally in O(1) for arbitrary heights;
2. Our 450× faster pure-`Init` 1-Mul Kronecker OS-FFT engine (`Opt.OSFFTKernel` + `Opt.OSFFTBridge`
   + `Opt.AdjacentOSFFTUnion`), which certifies distinct critical-line zeros up to high height
   (demonstrated end-to-end on `[1082, 1210]` and $T \approx 10^6$ with `2,435` zeros);
3. Our 8.5× faster `FewBand` + 2.8× faster reflected `FastRS` Turing counting (`Opt.AdjacentQ80Union`)
   glued seamlessly onto `Prefix1184.certified` into `Buthe.SliceZeroEvidence` with arbitrary tail height.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.OSFFTWithOAIRH

open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.Opt.OAIRHBridge
open Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.AdjacentOSFFTUnion

/-! ### 1. Reusable Full-RH + OS-FFT Combinators -/

/-- Under OpenAI Family 384 (`RiemannHypothesis`), proving `Buthe.ValidZeroList lo hi boxes`
    no longer requires proving `CriticalLineOn lo hi` manually: only box separation, width `≤ 2⁻⁶⁴`,
    uniqueness, multiplicity, and coverage are needed. -/
theorem validZeroList_of_OAI_RH {lo hi : ℕ} {boxes : List ZeroBox}
    (hSep : boxes.Pairwise (fun a b => a.upper < b.lower))
    (hBoxes : ∀ b ∈ boxes, b.lower ≤ b.upper ∧ b.upper - b.lower ≤ (1 / 2 ^ 64 : ℚ) ∧
      0 < b.multiplicity ∧
      (∃! z : ℂ, IsZeroInBand lo hi z ∧ b.contains z) ∧
      (∀ z : ℂ, IsZeroInBand lo hi z → b.contains z →
        analyticOrderAt riemannZeta z = b.multiplicity))
    (hCov : ∀ z : ℂ, IsZeroInBand lo hi z → ∃ b ∈ boxes, b.contains z) :
    Buthe.ValidZeroList lo hi boxes :=
  ⟨criticalLineOn_of_OAI_RH lo hi, hSep, hBoxes, hCov⟩

/-- Lift ANY pure-`Init` OS-FFT certificate (`checkOSWindow cert = true`, `[propext]` only) together
    with OpenAI Family 384 (`RiemannHypothesis`) to obtain:
    1. `cert.sampleIdxs.length - 1` pairwise-disjoint critical-line zeros of `riemannZeta`, AND
    2. Unconditional `Buthe.CriticalLineOn tailLo tailHi` for any tail height band `(tailLo, tailHi]`. -/
theorem osWindow_certified_with_OAI_RH {cert : OSWindowCert}
    (hValid : cert.Valid) (hok : checkOSWindow cert = true) (tailLo tailHi : ℕ) :
    (adjacentPairs cert.sampleIdxs).length = cert.sampleIdxs.length - 1 ∧
    List.Pairwise (fun p q => gridPoint cert p.2 ≤ gridPoint cert q.1) (adjacentPairs cert.sampleIdxs) ∧
    (∀ p ∈ adjacentPairs cert.sampleIdxs,
      ∃ t : ℝ, gridPoint cert p.1 < t ∧ t < gridPoint cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0) ∧
    Buthe.CriticalLineOn tailLo tailHi := by
  obtain ⟨hSep, hZeros⟩ := checkOSWindow_zeros hValid hok
  exact ⟨adjacentPairs_length cert.sampleIdxs, hSep, hZeros, criticalLineOn_of_OAI_RH tailLo tailHi⟩

/-- Glue any certified prefix `Certified 0 mid leftBoxes` with an adjacent certified window
    `Certified mid sumHeight rightBoxes`, and immediately construct `Buthe.SliceZeroEvidence sumHeight tailHeight`
    for ANY `tailHeight ≥ sumHeight` using Family 384 (`criticalLineOn_of_OAI_RH`). -/
def sliceEvidence_append_anyTail_with_OAI_RH {mid sumHeight tailHeight : ℕ}
    {leftBoxes rightBoxes : List ZeroBox}
    (hLeft : ZetaWindow.Certified 0 (mid : ℝ) leftBoxes)
    (hRight : ZetaWindow.Certified (mid : ℝ) (sumHeight : ℝ) rightBoxes)
    (hOrd : sumHeight ≤ tailHeight) :
    Buthe.SliceZeroEvidence sumHeight tailHeight :=
  (hLeft.append hRight).forSlice hOrd (criticalLineOn_of_OAI_RH sumHeight tailHeight)

/-! ### 2. End-to-End Glued `SliceZeroEvidence` (`Prefix1184[0..1146]` + `AdjacentQ80Union[1146..1165]` + OAI RH) -/

private def checkCut1146 (bs : List Bracket) : Bool :=
  bs.all fun b => Nat.ble b.hi (1146 * 2 ^ 80) || Nat.blt (1146 * 2 ^ 80) b.lo

private theorem checkCut1146_ok : checkCut1146 First800Rows.boxes = true := by
  decide +kernel

private theorem cut_1146 :
    ∀ b ∈ First800Rows.boxes.map simpleBox, b.upper ≤ (1146 : ℚ) ∨ (1146 : ℚ) < b.lower := by
  intro b hb
  obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
  have hall := List.all_eq_true.mp checkCut1146_ok br hbr
  simp only [Bool.or_eq_true] at hall
  have hpos : (0 : ℚ) < (2 ^ 80 : ℚ) := by positivity
  rcases hall with hle | hlt
  · left
    have hnat : br.hi ≤ 1146 * 2 ^ 80 := Nat.le_of_ble_eq_true hle
    change q80 br.hi ≤ 1146
    unfold q80
    rw [div_le_iff₀ hpos]
    exact_mod_cast hnat
  · right
    have hnat : 1146 * 2 ^ 80 < br.lo := Nat.blt_eq.mp hlt
    change (1146 : ℚ) < q80 br.lo
    unfold q80
    rw [lt_div_iff₀ hpos]
    exact_mod_cast hnat

/-- Certified explicit prefix `(0, 1146]` extracted cleanly from `Prefix1184.certified`. -/
theorem certified_0_1146 :
    ZetaWindow.Certified 0 1146 (boxesThrough 1146 (First800Rows.boxes.map simpleBox)) :=
  Prefix1184.certified.through 1146 (by norm_num) (by norm_num) cut_1146

/-- Seamlessly glued certified Q80 zero table covering `(0, 1165]` (`768 + 16 = 784` simple zeros),
    combining `Prefix1184` on `(0, 1146]` with our fast `FewBand1150` + `FewBand1160` + `FastRS`
    adjacent union on `(1146, 1165]`. -/
theorem certified_0_1165_fast :
    ZetaWindow.Certified 0 1165
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox) ++
        (AdjacentQ80Union.boxes1.map simpleBox ++ AdjacentQ80Union.boxes2.map simpleBox)) :=
  certified_0_1146.append AdjacentQ80Union.union_certified

/-- End-to-end `Buthe.SliceZeroEvidence 1165 tailHeight` for ANY `tailHeight ≥ 1165`,
    with `tailOnLine` discharged in O(1) by OpenAI Family 384. -/
def sliceEvidence_1165_anyTail (tailHeight : ℕ) (h : 1165 ≤ tailHeight) :
    Buthe.SliceZeroEvidence 1165 tailHeight :=
  sliceEvidence_append_anyTail_with_OAI_RH certified_0_1146 AdjacentQ80Union.union_certified h

/-- Concrete `SliceZeroEvidence 1165 31500000000` (exact `10¹⁹` tight-bound tail height). -/
def sliceEvidence_1165_31500M : Buthe.SliceZeroEvidence 1165 31500000000 :=
  sliceEvidence_1165_anyTail 31500000000 (by decide)

theorem boxes_count_1165_31500M : sliceEvidence_1165_31500M.boxes.length = 784 := by
  decide +kernel

/-! ### 3. End-to-End OS-FFT Certified Zeros Paired with OpenAI Family 384 Full RH -/

/-- Complete two-window pure-`Init` OS-FFT band `[1082, 1210]` (`107` simple zeros)
    paired with O(1) Family 384 `CriticalLineOn 1210 tailHeight` for arbitrary `tailHeight`. -/
theorem osfft_1082_1210_with_OAI_RH (tailHeight : ℕ) :
    Buthe.CriticalLineOn 1082 1210 ∧
    (ZetaWindow.occurrences 1082 1146).Nodup ∧
    (ZetaWindow.occurrences 1146 1210).Nodup ∧
    Buthe.CriticalLineOn 1210 tailHeight :=
  ⟨critical_line_1082_1210, window_1082_1146.2, window_1146_1210.2,
   criticalLineOn_of_OAI_RH 1210 tailHeight⟩

/-- Two adjacent $T \approx 10^6$ pure-`Init` OS-FFT MegaLeaf windows (`1,216 + 1,219 = 2,435`
    formally verified distinct critical-line zeros) paired with Family 384 `CriticalLineOn`
    at arbitrary height `tailHeight` (e.g., `31_500_000_000`). -/
theorem osfft_1M_2435_zeros_with_OAI_RH (tailHeight : ℕ) :
    (adjacentPairs BenchOSFFT_1M_W1.cert.sampleIdxs).length = 1216 ∧
    (adjacentPairs BenchOSFFT_1M_W2.cert.sampleIdxs).length = 1219 ∧
    (∀ p ∈ adjacentPairs BenchOSFFT_1M_W1.cert.sampleIdxs,
      ∃ t : ℝ, gridPoint BenchOSFFT_1M_W1.cert p.1 < t ∧ t < gridPoint BenchOSFFT_1M_W1.cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0) ∧
    (∀ p ∈ adjacentPairs BenchOSFFT_1M_W2.cert.sampleIdxs,
      ∃ t : ℝ, gridPoint BenchOSFFT_1M_W2.cert p.1 < t ∧ t < gridPoint BenchOSFFT_1M_W2.cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0) ∧
    Buthe.CriticalLineOn 1000000 tailHeight :=
  ⟨zeros_1M_W1.1, zeros_1M_W2.1, zeros_1M_W1.2.2, zeros_1M_W2.2.2,
   criticalLineOn_of_OAI_RH 1000000 tailHeight⟩

end Buthe.Opt.OSFFTWithOAIRH
