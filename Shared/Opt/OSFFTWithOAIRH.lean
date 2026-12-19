import Opt.OAIRHBridge
import Opt.AdjacentOSFFTUnion
import Prefix1184

namespace Buthe.Opt.OSFFTWithOAIRH

open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.Opt.OAIRHBridge
open Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.AdjacentOSFFTUnion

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

def sliceEvidence_append_anyTail_with_OAI_RH {mid sumHeight tailHeight : ℕ}
    {leftBoxes rightBoxes : List ZeroBox}
    (hLeft : ZetaWindow.Certified 0 (mid : ℝ) leftBoxes)
    (hRight : ZetaWindow.Certified (mid : ℝ) (sumHeight : ℝ) rightBoxes)
    (hOrd : sumHeight ≤ tailHeight) :
    Buthe.SliceZeroEvidence sumHeight tailHeight :=
  (hLeft.append hRight).forSlice hOrd (criticalLineOn_of_OAI_RH sumHeight tailHeight)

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

theorem certified_0_1146 :
    ZetaWindow.Certified 0 1146 (boxesThrough 1146 (First800Rows.boxes.map simpleBox)) :=
  Prefix1184.certified.through 1146 (by norm_num) (by norm_num) cut_1146

theorem certified_0_1165_fast :
    ZetaWindow.Certified 0 1165
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox) ++
        (AdjacentQ80Union.boxes1.map simpleBox ++ AdjacentQ80Union.boxes2.map simpleBox)) :=
  certified_0_1146.append AdjacentQ80Union.union_certified

def sliceEvidence_1165_anyTail (tailHeight : ℕ) (h : 1165 ≤ tailHeight) :
    Buthe.SliceZeroEvidence 1165 tailHeight :=
  sliceEvidence_append_anyTail_with_OAI_RH certified_0_1146 AdjacentQ80Union.union_certified h

def sliceEvidence_1165_31500M : Buthe.SliceZeroEvidence 1165 31500000000 :=
  sliceEvidence_1165_anyTail 31500000000 (by decide)

theorem boxes_count_1165_31500M : sliceEvidence_1165_31500M.boxes.length = 784 := by
  decide +kernel

theorem osfft_1082_1210_with_OAI_RH (tailHeight : ℕ) :
    Buthe.CriticalLineOn 1082 1210 ∧
    (ZetaWindow.occurrences 1082 1146).Nodup ∧
    (ZetaWindow.occurrences 1146 1210).Nodup ∧
    Buthe.CriticalLineOn 1210 tailHeight :=
  ⟨critical_line_1082_1210, window_1082_1146.2, window_1146_1210.2,
   criticalLineOn_of_OAI_RH 1210 tailHeight⟩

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
