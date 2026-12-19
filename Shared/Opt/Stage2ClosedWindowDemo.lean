import Opt.Stage3BandlimitedEndToEnd

/-!
# Stage-2 Closed Single-Window End-to-End Demo (`Opt/Stage2ClosedWindowDemo.lean`)

Provides 100% closed single-window Stage-2 certificates combining:
- `ValidWideZeroList lo hi boxes` (verified zero count matching Turing / `WindowTuring` bounds,
  exact equality `ZetaWindow.count lo hi = boxes.length` with zero missing zeros, strictly ordered
  isolated boxes, simple zeros on `Re(s) = 1/2`),
- `MidErrBand.Good` and `checkMidErrBandRows` band summaries, plugged directly into
  `Stage3BandlimitedEndToEnd.gvMidErrConstWeighted_grouped_sound` (plus lossless Q20 → Q80
  rescaling via `wideBoxOfRat_scalePair`),
- 1-to-1 strict nesting inside the pure-`Init` OS-FFT window `BenchOSFFT_1146.cert`, and
- O(1) tail critical-line discharge via OpenAI Family 384 (`OAIRHBridge.criticalLineOn_of_OAI_RH`).

Instantiated concretely on TWO real windows:
1. **Window 1 — `(1146, 1165]` (`16` real zeros, Q20 `width = 3·2⁻²⁰ ≈ 2.86 × 10⁻⁶`)**:
   production-tight `gvMidErrConstWeighted ≤ 3778 / 2³⁰ ≈ 3.52 × 10⁻⁶` at `H = 3.15 × 10¹⁰`,
   `x ≤ 10¹⁹`, plus lossless Q80 (`s = 2⁶⁰`) rescaling.
2. **Window 2 — Full 64-unit OS-FFT window `(1146, 1210]` (`54` real zeros, `den = 64`)**:
   all `54` real zeros certified in 1 shot via `FastRS.checkOneShotTableRS`, strictly nested 1-to-1
   inside all `54` intervals of `BenchOSFFT_1146.cert`, matching Turing bounds `768 ≤ N(1146)` and
   `count 0 1210 ≤ 822`, with `MidErrBand.Good`, `gvMidErrConstWeighted_grouped_sound`, and glued
   prefix `ValidWideZeroList 0 1210` (`822` zeros total).

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO warnings.
-/

namespace Buthe.Opt.Stage2ClosedWindowDemo

open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow
open Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.AdjacentOSFFTUnion Buthe.StageTwo.Opt.AdjacentQ80Union
open Buthe.Opt.OAIRHBridge Buthe.Opt.OSFFTWithOAIRH Buthe.Opt.OSFFTRefineQ80
open Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd

set_option maxRecDepth 262144

/-! ### 1. Exact Zero-Count Equality, Lossless Band Rescaling & Generic Closed-Window Combinator -/

private lemma analyticOrderAt_zeta_ne_top_demo {z : ℂ} (hz1 : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hAn : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    hOpen.analyticOnNhd isOpen_compl_singleton
  have hConn : IsConnected ({(1 : ℂ)}ᶜ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp) 1
  refine hAn.analyticOrderAt_ne_top_of_isPreconnected hConn.isPreconnected
    (x := 2) (by simp) (by simpa using hz1) ?_
  have hz2 : riemannZeta (2 : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num)
  exact fun h => hz2 (analyticOrderAt_eq_top.mp h).self_of_nhds

/-- Any `ValidWideZeroList lo hi boxes` whose boxes all have multiplicity `1` has exact zero count
    `ZetaWindow.count lo hi = boxes.length` (zero missing zeros, zero extra boxes). -/
theorem count_eq_length_of_validWideZeroList_simple {lo hi : ℕ} {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList lo hi boxes)
    (hmult : ∀ b ∈ boxes, b.multiplicity = 1) :
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = boxes.length := by
  classical
  obtain ⟨_, hSep, hEach, hCov⟩ := hval
  rw [ZetaWindow.count_eq_sum]
  generalize hS_def : (Set.Finite.toFinset _) = S
  have hmemS : ∀ z : ℂ, z ∈ S ↔ Buthe.IsZeroInBand lo hi z := fun z => by
    rw [← hS_def]; simp [Buthe.IsZeroInBand, ZetaWindow.IsZero]
  have horder1 : ∀ z ∈ S, analyticOrderNatAt riemannZeta z = 1 := by
    intro z hz
    have hzb : Buthe.IsZeroInBand lo hi z := (hmemS z).mp hz
    obtain ⟨b, hb, hcon⟩ := hCov z hzb
    have hm := (hEach b hb).2.2.2 z hzb hcon
    rw [hmult b hb, Nat.cast_one] at hm
    have hz1 : z ≠ 1 := by rintro rfl; have := hzb.2.1; simp at this
    have hcast := Nat.cast_analyticOrderNatAt (analyticOrderAt_zeta_ne_top_demo hz1)
    rw [hm] at hcast
    exact Nat.cast_injective (hcast.trans Nat.cast_one.symm)
  rw [Finset.sum_congr rfl horder1, Finset.sum_const, smul_eq_mul, mul_one]
  let pick : Fin boxes.length → ℂ := fun i =>
    Classical.choose (hEach boxes[i] (List.getElem_mem i.2)).2.2.1
  have hpick_spec : ∀ i : Fin boxes.length,
      Buthe.IsZeroInBand lo hi (pick i) ∧ boxes[i].contains (pick i) := fun i =>
    (Classical.choose_spec (hEach boxes[i] (List.getElem_mem i.2)).2.2.1).1
  have hcard : (Finset.univ : Finset (Fin boxes.length)).card = S.card := by
    refine Finset.card_bij (fun i _ => pick i) ?_ ?_ ?_
    · intro i _
      exact (hmemS (pick i)).mpr (hpick_spec i).1
    · intro i _ j _ hij
      by_contra hne
      have hord : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      have hpw := List.pairwise_iff_getElem.mp hSep
      rcases hord with hlt | hlt
      · have hsepQ : boxes[i.1].upper < boxes[j.1].lower := hpw i.1 j.1 i.2 j.2 hlt
        have hsepR : (boxes[i.1].upper : ℝ) < (boxes[j.1].lower : ℝ) := by exact_mod_cast hsepQ
        have hi_c : (pick i).im ≤ (boxes[i.1].upper : ℝ) := (hpick_spec i).2.2
        have hj_c : (boxes[j.1].lower : ℝ) ≤ (pick j).im := (hpick_spec j).2.1
        rw [← hij] at hj_c
        linarith
      · have hsepQ : boxes[j.1].upper < boxes[i.1].lower := hpw j.1 i.1 j.2 i.2 hlt
        have hsepR : (boxes[j.1].upper : ℝ) < (boxes[i.1].lower : ℝ) := by exact_mod_cast hsepQ
        have hj_c : (pick j).im ≤ (boxes[j.1].upper : ℝ) := (hpick_spec j).2.2
        have hi_c : (boxes[i.1].lower : ℝ) ≤ (pick i).im := (hpick_spec i).2.1
        rw [hij] at hi_c
        linarith
    · intro z hz
      have hzb := (hmemS z).mp hz
      obtain ⟨b, hb, hcon⟩ := hCov z hzb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
      have huniq := (Classical.choose_spec (hEach boxes[i] (List.getElem_mem hi)).2.2.1).2
      exact (huniq z ⟨hzb, hcon⟩).symm
  rw [← hcard, Finset.card_fin]

/-- Lossless integer rescaling of a `MidErrBand` by factor `s` (e.g. `s = 2⁶⁰` for Q20 → Q80). -/
def scaleBand (s : ℕ) (b : MidErrBand) : MidErrBand where
  base := b.base * s
  width := b.width * s
  count := b.count
  rows := b.rows.map (scalePair s)

theorem scaleBand_good {s den : ℕ} {b : MidErrBand} (hgood : b.Good den) :
    (scaleBand s b).Good (den * s) := by
  obtain ⟨hbase, hcnt, hrows⟩ := hgood
  refine ⟨Nat.mul_le_mul_right s hbase, by simpa [scaleBand] using hcnt, ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h1, h2, h3⟩ := hrows p hp
  refine ⟨Nat.mul_le_mul_right s h1, Nat.mul_le_mul_right s h2, ?_⟩
  dsimp only [scaleBand, scalePair]
  rw [← Nat.sub_mul]
  exact Nat.mul_le_mul_right s h3

theorem scaleBand_boxes_eq {s : ℕ} (hs : 0 < s) (den : ℕ) (b : MidErrBand) :
    (scaleBand s b).rows.map (wideBoxOfRat (den * s)) = b.rows.map (wideBoxOfRat den) := by
  simp only [scaleBand, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  exact wideBoxOfRat_scalePair hs den p

theorem scaleBand_virtualBox (s : ℕ) (b : MidErrBand) :
    (scaleBand s b).virtualBox = scalePair s b.virtualBox := by
  simp only [MidErrBand.virtualBox, scaleBand, scalePair, Prod.mk.injEq, true_and]
  ring

/-- **Generic Closed Single-Window Stage-2 Theorem**:
    Combines 1-shot bracket geometry, critical-line zero witnesses, a Turing count upper bound,
    `checkMidErrBandRows`, `checkGVMidErrWeightedRatQ30`, and OAI Family 384 RH into a complete
    Stage-2 window ready to plug into `Stage3BandlimitedEndToEnd.gvMidErrConstWeighted_grouped_sound`. -/
theorem closedStage2Window_of_oneShot_with_band
    {lo hi den H tMaxNum limQ30 : ℕ} {Tmax : ℝ} {band : MidErrBand}
    (hden : 0 < den) (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (hGeom : checkOneShotGeomAux (lo * den) (hi * den) band.rows = true)
    (hHasZero : ∀ p ∈ band.rows,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ band.rows.length)
    (hRows : checkMidErrBandRows den band.base band.width band.count band.rows = true)
    (hMid : checkGVMidErrWeightedRatQ30 H tMaxNum den limQ30 [band.virtualBox] = true)
    (tailHeight : ℕ) :
    ValidWideZeroList lo hi (band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length ∧
    band.Good den ∧
    gvMidErrConstWeighted (H : ℝ) (([band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
      (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn hi tailHeight := by
  have hVW := validWideZeroList_of_oneShot hden hGeom hHasZero hCount
  have hEq : ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length := by
    have h := count_eq_length_of_validWideZeroList_simple hVW (by
      intro b hb
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
      rfl)
    simpa [List.length_map] using h
  have hGood : band.Good den := checkMidErrBandRows_sound hRows
  have hErr := gvMidErrConstWeighted_grouped_sound hden hH hT0 hTle
    (bs := [band]) (fun b hb => by simpa [List.mem_singleton.mp hb] using hGood) hMid
  exact ⟨hVW, hEq, hGood, hErr, criticalLineOn_of_OAI_RH hi tailHeight⟩

/-! ### 2. Concrete Closed Window 1: Production-Tight Q20 `(1146, 1165]` (`16` Zeros) + Q80 Rescaling -/

/-- Height-band summary wrapping all `16` production-tight Q20 zero brackets (`width = 3·2⁻²⁰`)
    on `(1146, 1165]` (`OneShotZeroBracket.oneShotBracketsQ20`). -/
def bandQ20_1146_1165 : MidErrBand where
  base := 1146 * 2 ^ 20
  width := 3
  count := 16
  rows := oneShotBracketsQ20

private theorem bandQ20_1146_1165_rows_ok :
    checkMidErrBandRows (2 ^ 20) bandQ20_1146_1165.base bandQ20_1146_1165.width
      bandQ20_1146_1165.count bandQ20_1146_1165.rows = true := by
  decide +kernel

private theorem bandQ20_1146_1165_mid_ok :
    checkGVMidErrWeightedRatQ30 31500000000 44 (2 ^ 20) 3778 [bandQ20_1146_1165.virtualBox] = true := by
  decide +kernel

private lemma log_1e19_bounds :
    0 ≤ Real.log ((10 ^ 19 : ℕ) : ℝ) ∧ Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ ((44 : ℕ) : ℝ) :=
  ⟨Real.log_nonneg (by norm_num), log_1e19_le_gv_tHi.trans (by norm_num)⟩

/-- **Closed Single-Window Stage-2 Theorem on `(1146, 1165]` (`16` Real Zeros, Q20 `width = 3·2⁻²⁰`)**:
    Proves `ValidWideZeroList 1146 1165`, exact count `ZetaWindow.count 1146 1165 = 16`,
    `MidErrBand.Good (2^20)`, grouped midpoint error `≤ 3778 / 2³⁰ ≈ 3.52 × 10⁻⁶` at
    `H = 3.15 × 10¹⁰, x ≤ 10¹⁹` via `gvMidErrConstWeighted_grouped_sound`, 1-to-1 strict nesting
    inside `BenchOSFFT_1146.cert`, and OAI Family 384 tail `CriticalLineOn 1165 31500000000`. -/
theorem closedWindow_1146_1165_Q20 :
    ValidWideZeroList 1146 1165 (bandQ20_1146_1165.rows.map (wideBoxOfRat (2 ^ 20))) ∧
    ZetaWindow.count (1146 : ℝ) (1165 : ℝ) = 16 ∧
    bandQ20_1146_1165.Good (2 ^ 20) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ)
        (([bandQ20_1146_1165].flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 20)))
        (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (3778 : ℝ) / (2 : ℝ) ^ 30 ∧
    osPairs_1146_1165.length = bandQ20_1146_1165.rows.length ∧
    Buthe.CriticalLineOn 1165 31500000000 := by
  have hOne := oneShotQ20_validWideZeroList_1146_1165
  have hGood : bandQ20_1146_1165.Good (2 ^ 20) := checkMidErrBandRows_sound bandQ20_1146_1165_rows_ok
  have hCnt : ZetaWindow.count (1146 : ℝ) (1165 : ℝ) = 16 := by
    have h := count_eq_length_of_validWideZeroList_simple hOne.1 (by
      intro b hb; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; rfl)
    have hlen : (oneShotBracketsQ20.map (wideBoxOfRat (2 ^ 20))).length = 16 := by decide
    exact h.trans hlen
  have hErr := gvMidErrConstWeighted_grouped_sound (by decide : 0 < 2 ^ 20)
    (by decide : 0 < 31500000000) log_1e19_bounds.1 log_1e19_bounds.2
    (bs := [bandQ20_1146_1165])
    (fun b hb => by simpa [List.mem_singleton.mp hb] using hGood)
    bandQ20_1146_1165_mid_ok
  exact ⟨hOne.1, hCnt, hGood, hErr, hOne.2.1, criticalLineOn_of_OAI_RH 1165 31500000000⟩

/-- Lossless Q80 rescaling (`s = 2⁶⁰`, `den = 2⁸⁰`) of `bandQ20_1146_1165` via `wideBoxOfRat_scalePair`. -/
def bandQ80_1146_1165 : MidErrBand :=
  scaleBand (2 ^ 60) bandQ20_1146_1165

theorem closedWindow_1146_1165_Q80_scaled :
    ValidWideZeroList 1146 1165 (bandQ80_1146_1165.rows.map (wideBoxOfRat (2 ^ 80))) ∧
    bandQ80_1146_1165.Good (2 ^ 80) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ)
        (([bandQ80_1146_1165].flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 80)))
        (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (3778 : ℝ) / (2 : ℝ) ^ 30 := by
  have hQ80 : (2 ^ 20 : ℕ) * (2 ^ 60 : ℕ) = 2 ^ 80 := by norm_num
  have hBoxes : bandQ80_1146_1165.rows.map (wideBoxOfRat (2 ^ 80)) =
      bandQ20_1146_1165.rows.map (wideBoxOfRat (2 ^ 20)) := by
    rw [← hQ80]; exact scaleBand_boxes_eq (by positivity) (2 ^ 20) bandQ20_1146_1165
  have hGood : bandQ80_1146_1165.Good (2 ^ 80) := by
    rw [← hQ80]; exact scaleBand_good closedWindow_1146_1165_Q20.2.2.1
  have hErr := closedWindow_1146_1165_Q20.2.2.2.1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hErr ⊢
  rw [hBoxes]
  exact ⟨closedWindow_1146_1165_Q20.1, hGood, hErr⟩

/-! ### 3. Concrete Closed Window 2: `(1165, 1210]` (`38` Zeros) & Full 64-Unit `(1146, 1210]` (`54` Zeros) -/

/-- The `38` real zeta zeros in `(1165, 1210]` at `den = 64`, uniform width `6 / 64 = 3 / 32`,
    strictly nested 1-to-1 inside pairs `16..53` of `BenchOSFFT_1146.cert`. -/
def brackets38_1165_1210 : List (Nat × Nat) := [
  (74574, 74580), (74681, 74687), (74755, 74761), (74858, 74864), (74907, 74913), (75013, 75019),
  (75089, 75095), (75148, 75154), (75211, 75217), (75302, 75308), (75332, 75338), (75498, 75504),
  (75559, 75565), (75598, 75604), (75682, 75688), (75755, 75761), (75847, 75853), (75893, 75899),
  (75987, 75993), (76084, 76090), (76155, 76161), (76252, 76258), (76299, 76305), (76370, 76376),
  (76404, 76410), (76543, 76549), (76610, 76616), (76713, 76719), (76756, 76762), (76831, 76837),
  (76913, 76919), (76998, 77004), (77044, 77050), (77116, 77122), (77237, 77243), (77339, 77345),
  (77372, 77378), (77430, 77436)
]

def band64_1165_1210 : MidErrBand where
  base := 1165 * 64
  width := 6
  count := 38
  rows := brackets38_1165_1210

/-- Unified 2-band Q20 summary for the full 64-unit window `(1146, 1210]` (`16 + 38 = 54` zeros). -/
def bands2_1146_1210_Q20 : List MidErrBand :=
  [bandQ20_1146_1165, scaleBand (2 ^ 14) band64_1165_1210]

def runOneShot38RS64 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkOneShotTableRS AdjacentQ80Union.anchor t 4 64 1165 1210 brackets38_1165_1210
  | none => false

private theorem runOneShot38RS64_ok : runOneShot38RS64 = true := by decide +kernel

private theorem nested38_in_BenchOSFFT_1146_ok :
    checkOneShotNestedInOS BenchOSFFT_1146.cert 20
      ((adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).drop 16)
      (brackets38_1165_1210.map (scalePair (2 ^ 14))) = true := by
  decide +kernel

private theorem band64_1165_1210_rows_ok :
    checkMidErrBandRows 64 band64_1165_1210.base band64_1165_1210.width
      band64_1165_1210.count band64_1165_1210.rows = true := by
  decide +kernel

private theorem band64_1165_1210_mid_ok :
    checkGVMidErrWeightedRatQ30 31500000000 44 64 288953829 [band64_1165_1210.virtualBox] = true := by
  decide +kernel

private theorem bands2_1146_1210_Q20_mid_ok :
    checkGVMidErrWeightedRatQ30 31500000000 44 (2 ^ 20) 288957607
      (bands2_1146_1210_Q20.map MidErrBand.virtualBox) = true := by
  decide +kernel

/-- **Closed Single-Window Stage-2 Theorem on `(1165, 1210]` (`38` Real Zeros, `FastRS` 1-Shot)**:
    Proves `ValidWideZeroList 1165 1210`, exact count `ZetaWindow.count 1165 1210 = 38`,
    `band64_1165_1210.Good 64`, `gvMidErrConstWeighted_grouped_sound` at `H = 3.15 × 10¹⁰`,
    and 1-to-1 strict nesting inside pairs `16..53` of `BenchOSFFT_1146.cert`. -/
theorem closedWindow_1165_1210_RS64 :
    ValidWideZeroList 1165 1210 (band64_1165_1210.rows.map (wideBoxOfRat 64)) ∧
    ZetaWindow.count (1165 : ℝ) (1210 : ℝ) = 38 ∧
    band64_1165_1210.Good 64 ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ)
        (([band64_1165_1210].flatMap MidErrBand.rows).map (wideBoxOfRat 64))
        (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (288953829 : ℝ) / (2 : ℝ) ^ 30 ∧
    ((adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).drop 16).length = 38 ∧
    (∀ (i : Nat) (_ : i < ((adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).drop 16).length)
       (_ : i < brackets38_1165_1210.length),
      gridPoint BenchOSFFT_1146.cert ((adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).drop 16)[i].1 <
        (brackets38_1165_1210[i].1 : ℝ) / (64 : ℝ) ∧
      (brackets38_1165_1210[i].2 : ℝ) / (64 : ℝ) <
        gridPoint BenchOSFFT_1146.cert ((adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).drop 16)[i].2) ∧
    Buthe.CriticalLineOn 1210 31500000000 := by
  have hRS := runOneShot38RS64_ok
  unfold runOneShot38RS64 at hRS
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at hRS
  | some t =>
    simp only [ht] at hRS
    have hCnt54 : ZetaWindow.count (1146 : ℝ) (1210 : ℝ) ≤ 54 :=
      ZetaWindow.window_bound (by norm_num) (by norm_num)
        AdjacentQ80Union.prefix_lower_1146 AdjacentOSFFTUnion.prefix_upper_1210
    have hSplit : ZetaWindow.count (1146 : ℝ) (1165 : ℝ) + ZetaWindow.count (1165 : ℝ) (1210 : ℝ) =
        ZetaWindow.count (1146 : ℝ) (1210 : ℝ) :=
      ZetaWindow.count_append (by norm_num) (by norm_num)
    have hCnt16 : ZetaWindow.count (1146 : ℝ) (1165 : ℝ) = 16 := closedWindow_1146_1165_Q20.2.1
    have hCntLe : ZetaWindow.count (1165 : ℝ) (1210 : ℝ) ≤ brackets38_1165_1210.length := by
      have hlen : brackets38_1165_1210.length = 38 := by decide
      omega
    have hVW := checkOneShotTableRS_validWideZeroList AdjacentQ80Union.anchor_valid
      (buildSieve_valid F128.zero_encloses ht) hRS hCntLe
    have hCntEq : ZetaWindow.count (1165 : ℝ) (1210 : ℝ) = 38 := by
      have h := count_eq_length_of_validWideZeroList_simple hVW (by
        intro b hb; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; rfl)
      have hlen : (brackets38_1165_1210.map (wideBoxOfRat 64)).length = 38 := by decide
      exact h.trans hlen
    have hGood : band64_1165_1210.Good 64 := checkMidErrBandRows_sound band64_1165_1210_rows_ok
    have hErr := gvMidErrConstWeighted_grouped_sound (by decide : 0 < 64)
      (by decide : 0 < 31500000000) log_1e19_bounds.1 log_1e19_bounds.2
      (bs := [band64_1165_1210])
      (fun b hb => by simpa [List.mem_singleton.mp hb] using hGood)
      band64_1165_1210_mid_ok
    have ⟨hlenNest, hNest⟩ := checkOneShotNestedInOS_sound
      (by decide : BenchOSFFT_1146.cert.tShift ≤ 20)
      ((adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).drop 16)
      (brackets38_1165_1210.map (scalePair (2 ^ 14)))
      nested38_in_BenchOSFFT_1146_ok
    have hPairsLen : ((adjacentPairs BenchOSFFT_1146.cert.sampleIdxs).drop 16).length = 38 := by
      rw [hlenNest, List.length_map]; decide
    refine ⟨hVW, hCntEq, hGood, hErr, hPairsLen, fun i hp hq => ?_,
      criticalLineOn_of_OAI_RH 1210 31500000000⟩
    have hq' : i < (brackets38_1165_1210.map (scalePair (2 ^ 14))).length := by simpa using hq
    have hi := hNest i hp hq'
    simp only [List.getElem_map, scalePair] at hi
    have hcast : ∀ n : Nat, ((n * 2 ^ 14 : Nat) : ℝ) / ((2 ^ 20 : Nat) : ℝ) = (n : ℝ) / (64 : ℝ) := by
      intro n; push_cast; ring
    rw [hcast, hcast] at hi
    exact ⟨hi.1, hi.2.2⟩

/-- **Closed Full 64-Unit OS-FFT Window `(1146, 1210]` (`54` Real Zeros, Unified 2-Band Q20)**:
    Glues `bandQ20_1146_1165` (`16` zeros) + `scaleBand (2^14) band64_1165_1210` (`38` zeros)
    into `ValidWideZeroList 1146 1210`, `ZetaWindow.count 1146 1210 = 54`, multi-band
    `MidErrBand.Good (2^20)`, `gvMidErrConstWeighted_grouped_sound`, and OAI RH tail! -/
theorem closedWindow_1146_1210_full54 :
    ValidWideZeroList 1146 1210
        ((bands2_1146_1210_Q20.flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 20))) ∧
    ZetaWindow.count (1146 : ℝ) (1210 : ℝ) = 54 ∧
    (∀ b ∈ bands2_1146_1210_Q20, b.Good (2 ^ 20)) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ)
        ((bands2_1146_1210_Q20.flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 20)))
        (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (288957607 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1210 31500000000 := by
  have hDenEq : (64 : ℕ) * (2 ^ 14 : ℕ) = 2 ^ 20 := by norm_num
  have hBoxes2 : (scaleBand (2 ^ 14) band64_1165_1210).rows.map (wideBoxOfRat (2 ^ 20)) =
      band64_1165_1210.rows.map (wideBoxOfRat 64) := by
    rw [← hDenEq]; exact scaleBand_boxes_eq (by positivity) 64 band64_1165_1210
  have hVW2 : ValidWideZeroList 1165 1210
      ((scaleBand (2 ^ 14) band64_1165_1210).rows.map (wideBoxOfRat (2 ^ 20))) := by
    rw [hBoxes2]; exact closedWindow_1165_1210_RS64.1
  have hVW : ValidWideZeroList 1146 1210
      ((bands2_1146_1210_Q20.flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 20))) := by
    simp only [bands2_1146_1210_Q20, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append]
    refine validWideZeroList_append (by decide) (by decide)
      closedWindow_1146_1165_Q20.1 hVW2 ?_ ?_
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hle : p.2 ≤ 1165 * 2 ^ 20 := by
        have hcheck : oneShotBracketsQ20.all (fun q => Nat.ble q.2 (1165 * 2 ^ 20)) = true := by
          decide +kernel
        exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hcheck p hp)
      unfold wideBoxOfRat
      exact (div_le_iff₀ (by positivity : (0 : ℚ) < ((2 ^ 20 : Nat) : ℚ))).mpr (by exact_mod_cast hle)
    · intro b hb
      rw [hBoxes2] at hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hgt : 1165 * 64 < p.1 := by
        have hcheck : brackets38_1165_1210.all (fun q => Nat.blt (1165 * 64) q.1) = true := by
          decide +kernel
        exact Nat.blt_eq.mp (List.all_eq_true.mp hcheck p hp)
      unfold wideBoxOfRat
      exact (lt_div_iff₀ (by norm_num : (0 : ℚ) < (64 : ℚ))).mpr (by exact_mod_cast hgt)
  have hCnt : ZetaWindow.count (1146 : ℝ) (1210 : ℝ) = 54 := by
    rw [← ZetaWindow.count_append (by norm_num : (1146 : ℝ) ≤ 1165) (by norm_num : (1165 : ℝ) ≤ 1210),
      closedWindow_1146_1165_Q20.2.1, closedWindow_1165_1210_RS64.2.1]
  have hGoodAll : ∀ b ∈ bands2_1146_1210_Q20, b.Good (2 ^ 20) := by
    intro b hb
    simp only [bands2_1146_1210_Q20, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact closedWindow_1146_1165_Q20.2.2.1
    · rw [← hDenEq]; exact scaleBand_good closedWindow_1165_1210_RS64.2.2.1
  have hErr := gvMidErrConstWeighted_grouped_sound (by decide : 0 < 2 ^ 20)
    (by decide : 0 < 31500000000) log_1e19_bounds.1 log_1e19_bounds.2
    hGoodAll bands2_1146_1210_Q20_mid_ok
  exact ⟨hVW, hCnt, hGoodAll, hErr, criticalLineOn_of_OAI_RH 1210 31500000000⟩

/-- **End-to-End Glued `ValidWideZeroList 0 1210` (`822` Real Zeros)**:
    Glues `Prefix1184` on `(0, 1146]` (`768` Q80 boxes) with the closed 2-band window
    `bands2_1146_1210_Q20` on `(1146, 1210]` (`54` boxes) across the exact seam `1146`. -/
theorem glued_0_1210_validWideZeroList :
    ValidWideZeroList 0 1210
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox) ++
        (bands2_1146_1210_Q20.flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 20))) ∧
    ZetaWindow.count (0 : ℝ) (1210 : ℝ) = 822 := by
  have h0 : ZetaWindow.Certified ((0 : ℕ) : ℝ) ((1146 : ℕ) : ℝ)
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox)) := by
    simpa using certified_0_1146
  have hVW : ValidWideZeroList 0 1210
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox) ++
        (bands2_1146_1210_Q20.flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 20))) := by
    refine validWideZeroList_append (by decide) (by decide)
      (ValidWideZeroList.of_validZeroList h0.valid_zero_list)
      closedWindow_1146_1210_full54.1 ?_ ?_
    · intro b hb; exact_mod_cast (h0.fits b hb).2
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hgt : 1146 * 2 ^ 20 < p.1 := by
        have hcheck : (bands2_1146_1210_Q20.flatMap MidErrBand.rows).all
            (fun q => Nat.blt (1146 * 2 ^ 20) q.1) = true := by decide +kernel
        exact Nat.blt_eq.mp (List.all_eq_true.mp hcheck p hp)
      unfold wideBoxOfRat
      exact (lt_div_iff₀ (by positivity : (0 : ℚ) < ((2 ^ 20 : Nat) : ℚ))).mpr (by exact_mod_cast hgt)
  have hCnt : ZetaWindow.count (0 : ℝ) (1210 : ℝ) = 822 := by
    have h0Cnt : ZetaWindow.count (0 : ℝ) (1146 : ℝ) = 768 := by
      have h := count_eq_length_of_validWideZeroList_simple
        (ValidWideZeroList.of_validZeroList h0.valid_zero_list) (by
          intro b hb
          have hm : b ∈ First800Rows.boxes.map simpleBox := by
            unfold boxesThrough at hb; exact (List.mem_filter.mp hb).1
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl)
      have h784 := OSFFTWithOAIRH.boxes_count_1165_31500M
      change (boxesThrough 1146 (First800Rows.boxes.map simpleBox) ++
        (AdjacentQ80Union.boxes1.map simpleBox ++ AdjacentQ80Union.boxes2.map simpleBox)).length = 784 at h784
      have h16 : (AdjacentQ80Union.boxes1.map simpleBox ++ AdjacentQ80Union.boxes2.map simpleBox).length = 16 := by
        simp only [List.length_append, List.length_map]
        have h1 : AdjacentQ80Union.boxes1.length = 8 := by decide
        have h2 : AdjacentQ80Union.boxes2.length = 8 := by decide
        omega
      rw [List.length_append, h16] at h784
      simpa using h.trans (by omega)
    rw [← ZetaWindow.count_append (by norm_num : (0 : ℝ) ≤ 1146) (by norm_num : (1146 : ℝ) ≤ 1210),
      h0Cnt, closedWindow_1146_1210_full54.2.1]
  exact ⟨hVW, hCnt⟩

end Buthe.Opt.Stage2ClosedWindowDemo
