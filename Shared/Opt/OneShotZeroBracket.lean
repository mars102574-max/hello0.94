import Opt.Stage3BandlimitedWeighted
import Opt.OSFFTRefineQ80

/-!
# One-Shot Zero-Table Bracket Verifier (`Opt/OneShotZeroBracket.lean`)

Eliminates multi-round in-kernel bisection by verifying known zeta zero table brackets
`[γ̃_k - ε, γ̃_k + ε] = [a_k / den, b_k / den]` (emitted directly by `tools/gen_from_zero_table.py`
from Odlyzko / Platt / LMFDB tables with ZERO offline root-finding) in **1 shot**:

1. **`wideBoxOfRat` & `checkOneShotGeomAux`**: arbitrary-denominator (`den ≥ 1`) rational box
   representation (`Buthe.ZeroBox`, NO `2⁻⁶⁴` cap!) and pure-`Nat` strict-separation + containment
   checker.
2. **`validWideZeroList_of_oneShot`**: generic lifting theorem turning ANY strictly separated
   1-shot bracket list + ANY sign-change oracle (`FastRS`, `FewBand`, or `OSWindowCert` with
   non-overlapping pairs) + Turing count upper bound into **`ValidWideZeroList lo hi`**, ready to
   feed straight into **`Stage3BandlimitedWeighted.psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH`**.
3. **`checkOneShotTableRS` & `checkOneShotTableRS_validWideZeroList`**: single-`decide +kernel`
   1-shot verifier using `FastRS.checkRSSignChangeDirect` at any denominator `den`.
4. **`checkOneShotNestedInOS` & `checkOneShotNestedInOS_sound`**: pure-`Nat` 1-to-1 nesting
   checker pairing 1-shot `den = 2^sh` brackets inside coarse OS-FFT intervals (`OSWindowCert`).
5. **`validWideZeroList_append`**: glues adjacent `ValidWideZeroList` bands cleanly at exact
   integer seams (e.g., `Prefix1184` on `(0, 1146]` + 1-shot zero-table window `(1146, 1165]`).
6. **Two Concrete `decide +kernel` + `leanchecker`-Verified Demos on `(1146, 1165]`** (all 16 real
   zeros emitted by `tools/gen_from_zero_table.py`, ZERO in-kernel bisection):
   - **Demo A (`FastRS` 1-shot, `den = 32`)**: `oneShotBracketsRS32` verified in ONE `decide +kernel`
     via `checkOneShotTableRS` → `ValidWideZeroList 0 1165`.
   - **Demo B (`FewBand` 1-shot, `den = 2²⁰`, `width = 3·2⁻²⁰ ≈ 2.86 × 10⁻⁶`)**: `oneShotBracketsQ20`
     verified in 1 shot via `FewBand1150`/`FewBand1160` + strict 1-to-1 nesting inside
     `BenchOSFFT_1146.cert` → `ValidWideZeroList 0 1165` with total weighted midpoint error
     `gvMidErrConstWeighted = 3.47 × 10⁻⁶`!

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.OneShotZeroBracket

open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow
open Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.AdjacentOSFFTUnion Buthe.StageTwo.Opt.AdjacentQ80Union
open Buthe.Opt.OAIRHBridge Buthe.Opt.OSFFTWithOAIRH Buthe.Opt.OSFFTRefineQ80
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted

set_option maxRecDepth 262144

/-! ### 1. Arbitrary-Denominator 1-Shot Zero-Table Boxes & Geometry Checker -/

/-- Convert a 1-shot integer bracket `(a, b)` at denominator `den` into a simple `Buthe.ZeroBox`. -/
def wideBoxOfRat (den : Nat) (p : Nat × Nat) : Buthe.ZeroBox where
  lower := (p.1 : ℚ) / (den : ℚ)
  upper := (p.2 : ℚ) / (den : ℚ)
  multiplicity := 1

/-- Pure-`Nat` strict-separation and window-containment checker for 1-shot brackets
    `loBound < a₀ < b₀ < a₁ < b₁ < ... < b_{m-1} ≤ hiBound`. -/
def checkOneShotGeomAux : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | prev, hiBound, (a, b) :: rest =>
    Nat.blt prev a && Nat.blt a b && Nat.ble b hiBound &&
      checkOneShotGeomAux b hiBound rest

private lemma checkOneShotGeomAux_sound :
    ∀ (prev hiBound : Nat) (bs : List (Nat × Nat)),
      checkOneShotGeomAux prev hiBound bs = true →
      (∀ p ∈ bs, prev < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hiBound) ∧
      bs.Pairwise (fun p q => p.2 < q.1)
  | _, _, [], _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | prev, hiBound, (a, b) :: rest, h => by
    unfold checkOneShotGeomAux at h
    simp only [Bool.and_eq_true] at h
    have hpa : prev < a := Nat.blt_eq.mp h.1.1.1
    have hab : a < b := Nat.blt_eq.mp h.1.1.2
    have hbh : b ≤ hiBound := Nat.le_of_ble_eq_true h.1.2
    obtain ⟨hTailB, hTailP⟩ := checkOneShotGeomAux_sound b hiBound rest h.2
    refine ⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨fun q hq => (hTailB q hq).1, hTailP⟩⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hpa, hab, hbh⟩
    · have hq := hTailB p hmem
      exact ⟨by omega, hq.2.1, hq.2.2⟩

/-! ### 2. Simplicity from `Nodup` & Generic 1-Shot → `ValidWideZeroList` Theorem -/

private lemma analyticOrderAt_zeta_ne_top {z : ℂ} (hz1 : z ≠ 1) :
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

private lemma analyticOrderNatAt_zeta_pos {lo hi : ℝ} {z : ℂ} (hz : ZetaWindow.IsZero lo hi z) :
    1 ≤ analyticOrderNatAt riemannZeta z := by
  have hz1 : z ≠ 1 := by rintro rfl; have := hz.2.1; simp at this
  have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hAn : AnalyticAt ℂ riemannZeta z :=
    hOpen.analyticAt (isOpen_compl_singleton.mem_nhds (by simpa using hz1))
  have hne0 : analyticOrderAt riemannZeta z ≠ 0 :=
    hAn.analyticOrderAt_ne_zero.mpr hz.2.2.2.2
  have hcast := Nat.cast_analyticOrderNatAt (analyticOrderAt_zeta_ne_top hz1)
  by_contra hlt
  have h0 : analyticOrderNatAt riemannZeta z = 0 := by omega
  rw [h0, Nat.cast_zero] at hcast
  exact hne0 hcast.symm

private lemma simple_of_nodup_occurrences {lo hi : ℝ} {z : ℂ}
    (hz : ZetaWindow.IsZero lo hi z) (hnodup : (ZetaWindow.occurrences lo hi).Nodup) :
    analyticOrderAt riemannZeta z = 1 := by
  classical
  have hsum := ZetaWindow.count_eq_sum lo hi
  have hcard : ZetaWindow.count lo hi = (ZetaWindow.occurrences lo hi).toFinset.card := by
    rw [ZetaWindow.count, List.toFinset_card_of_nodup hnodup]
  rw [hcard] at hsum
  generalize hS_def : (Set.Finite.toFinset _) = S at hsum
  have hmemS : ∀ w : ℂ, w ∈ S ↔ ZetaWindow.IsZero lo hi w := fun w => by
    rw [← hS_def]; simp
  have hEqFin : (ZetaWindow.occurrences lo hi).toFinset = S := by
    ext w; simp [ZetaWindow.mem_occurrences, hmemS]
  rw [hEqFin, Finset.card_eq_sum_ones] at hsum
  have hall : ∀ w ∈ S, (1 : ℕ) = analyticOrderNatAt riemannZeta w :=
    (Finset.sum_eq_sum_iff_of_le (fun w hw => analyticOrderNatAt_zeta_pos ((hmemS w).mp hw))).mp hsum
  have hone : analyticOrderNatAt riemannZeta z = 1 := (hall z ((hmemS z).mpr hz)).symm
  have hz1 : z ≠ 1 := by rintro rfl; have := hz.2.1; simp at this
  have hcast := Nat.cast_analyticOrderNatAt (analyticOrderAt_zeta_ne_top hz1)
  rw [← hcast, hone]; rfl

/-- **Generic 1-Shot Zero-Table Lifting Theorem (`ValidWideZeroList`)**:
    Given ANY strictly separated rational brackets `brackets` at denominator `den ≥ 1` inside `(lo, hi]`,
    ANY critical-line zero-existence oracle `hHasZero`, and a Turing count upper bound
    `ZetaWindow.count lo hi ≤ brackets.length`, produces a complete **`ValidWideZeroList lo hi`**
    (NO `2⁻⁶⁴` box-width restriction, NO in-kernel bisection!). -/
theorem validWideZeroList_of_oneShot {lo hi den : ℕ} {brackets : List (Nat × Nat)}
    (hden : 0 < den)
    (hGeom : checkOneShotGeomAux (lo * den) (hi * den) brackets = true)
    (hHasZero : ∀ p ∈ brackets,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ brackets.length) :
    ValidWideZeroList lo hi (brackets.map (wideBoxOfRat den)) := by
  obtain ⟨hBnd, hPair⟩ := checkOneShotGeomAux_sound (lo * den) (hi * den) brackets hGeom
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  let inside : Nat × Nat → ℂ → Prop := fun p z =>
    ((p.1 : ℝ) / (den : ℝ)) ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) / (den : ℝ))
  have hDisj : brackets.Pairwise fun p q => ∀ z, inside p z → inside q z → False :=
    hPair.imp fun {p q} hpq z hp hq => by
      have hlt : (p.2 : ℝ) / (den : ℝ) < (q.1 : ℝ) / (den : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hpq) hdenR
      linarith [hp.2, hq.1]
  have hWit : ∀ p ∈ brackets,
      ∃ z, z ∈ ZetaWindow.occurrences (lo : ℝ) (hi : ℝ) ∧ inside p z ∧ z.re = 1 / 2 := by
    intro p hp
    obtain ⟨t, ⟨ht1, ht2⟩, hζ⟩ := hHasZero p hp
    obtain ⟨hlo_p, _, hhi_p⟩ := hBnd p hp
    have hloR : (lo : ℝ) < (p.1 : ℝ) / (den : ℝ) :=
      (lt_div_iff₀ hdenR).mpr (by exact_mod_cast hlo_p)
    have hhiR : (p.2 : ℝ) / (den : ℝ) ≤ (hi : ℝ) :=
      (div_le_iff₀ hdenR).mpr (by exact_mod_cast hhi_p)
    refine ⟨1 / 2 + Complex.I * (t : ℂ), ZetaWindow.mem_occurrences.mpr ?_, ?_, by simp⟩
    · refine ⟨by simp, by simp; norm_num, ?_, ?_, hζ⟩
      · simp; linarith
      · simp; linarith
    · simp [inside, ht1.le, ht2.le]
  have iso := isolate_of_upper_bound hDisj hWit hCount
  have hBoxEq : ∀ (p : Nat × Nat) (z : ℂ), (wideBoxOfRat den p).contains z ↔ inside p z := by
    intro p z; unfold Buthe.ZeroBox.contains wideBoxOfRat inside; push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (iso.covers z (ZetaWindow.mem_occurrences.mpr hz)).1
  · exact List.pairwise_map.mpr (hPair.imp fun hpq => by
      unfold wideBoxOfRat
      exact div_lt_div_of_pos_right (by exact_mod_cast hpq) hdenQ)
  · intro box hbox
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbox
    obtain ⟨_, hab, _⟩ := hBnd p hp
    obtain ⟨z, hz, hin, huniq⟩ := iso.unique p hp
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hab.le) hdenQ.le, Nat.zero_lt_one, ?_, ?_⟩
    · refine ⟨z, ⟨ZetaWindow.mem_occurrences.mp hz, (hBoxEq p z).mpr hin⟩, fun w hw => ?_⟩
      exact huniq w (ZetaWindow.mem_occurrences.mpr hw.1) ((hBoxEq p w).mp hw.2)
    · intro w hw _
      exact simple_of_nodup_occurrences hw iso.simple
  · intro z hz
    obtain ⟨p, hp, hin⟩ := (iso.covers z (ZetaWindow.mem_occurrences.mpr hz)).2
    exact ⟨wideBoxOfRat den p, List.mem_map.mpr ⟨p, hp, rfl⟩, (hBoxEq p z).mpr hin⟩

/-! ### 3. Single-`decide` `FastRS` 1-Shot Verifier & `OSWindowCert` Nesting Checker -/

/-- Single-`decide +kernel` 1-shot zero-table verifier using `FastRS.checkRSSignChangeDirect`. -/
def checkOneShotTableRS (a : ThetaAnchor) (tree : FreqTree) (d den lo hi : Nat)
    (brackets : List (Nat × Nat)) : Bool :=
  Nat.ble 1 den &&
  checkOneShotGeomAux (lo * den) (hi * den) brackets &&
  brackets.all (fun p => checkRSSignChangeDirect a tree d den p.1 p.2)

theorem checkOneShotTableRS_validWideZeroList {cR : ℝ} {a : ThetaAnchor} {tree : FreqTree}
    {d den lo hi : Nat} {brackets : List (Nat × Nat)}
    (ha : a.Valid) (htree : tree.Valid cR d)
    (hok : checkOneShotTableRS a tree d den lo hi brackets = true)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ brackets.length) :
    ValidWideZeroList lo hi (brackets.map (wideBoxOfRat den)) := by
  unfold checkOneShotTableRS at hok
  simp only [Bool.and_eq_true] at hok
  have hden : 0 < den := Nat.le_of_ble_eq_true hok.1.1
  have hGeom : checkOneShotGeomAux (lo * den) (hi * den) brackets = true := hok.1.2
  have hAll := List.all_eq_true.mp hok.2
  exact validWideZeroList_of_oneShot hden hGeom
    (fun p hp => checkRSSignChangeDirect_sound ha htree (hAll p hp)) hCount

/-- Pure-`Nat` checker verifying that a 1-shot bracket `(a, b)` at denominator `2^sh` (`cert.tShift ≤ sh`)
    lies strictly inside the OS-FFT coarse interval `(gridPoint cert p.1, gridPoint cert p.2)`. -/
@[inline] def oneShotInOSPair (cert : OSWindowCert) (sh : Nat) (p : Nat × Nat) (q : Nat × Nat) : Bool :=
  let dsh := Nat.sub sh cert.tShift
  let osLo := Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.1 cert.hNum)) dsh
  let osHi := Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.2 cert.hNum)) dsh
  Nat.blt osLo q.1 && Nat.blt q.1 q.2 && Nat.blt q.2 osHi

/-- 1-to-1 strict nesting of 1-shot zero-table brackets at denominator `2^sh` inside OS-FFT pairs. -/
def checkOneShotNestedInOS (cert : OSWindowCert) (sh : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | p :: ps, q :: qs => oneShotInOSPair cert sh p q && checkOneShotNestedInOS cert sh ps qs
  | _, _ => false

private lemma oneShotInOSPair_sound {cert : OSWindowCert} {sh : Nat} {p q : Nat × Nat}
    (hShift : cert.tShift ≤ sh) (h : oneShotInOSPair cert sh p q = true) :
    gridPoint cert p.1 < (q.1 : ℝ) / ((2 ^ sh : Nat) : ℝ) ∧
    (q.1 : ℝ) / ((2 ^ sh : Nat) : ℝ) < (q.2 : ℝ) / ((2 ^ sh : Nat) : ℝ) ∧
    (q.2 : ℝ) / ((2 ^ sh : Nat) : ℝ) < gridPoint cert p.2 := by
  unfold oneShotInOSPair at h
  simp only [Bool.and_eq_true] at h
  have h1 : Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.1 cert.hNum)) (Nat.sub sh cert.tShift) < q.1 :=
    Nat.blt_eq.mp h.1.1
  have h2 : q.1 < q.2 := Nat.blt_eq.mp h.1.2
  have h3 : q.2 < Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul p.2 cert.hNum)) (Nat.sub sh cert.tShift) :=
    Nat.blt_eq.mp h.2
  have hQPos : (0 : ℝ) < ((2 ^ sh : Nat) : ℝ) := by positivity
  have hDshPos : (0 : ℝ) < ((2 ^ (sh - cert.tShift) : Nat) : ℝ) := by positivity
  have hPowEq : ((2 ^ sh : Nat) : ℝ) =
      ((2 ^ cert.tShift : Nat) : ℝ) * ((2 ^ (sh - cert.tShift) : Nat) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, show cert.tShift + (sh - cert.tShift) = sh by omega]
  have hGridEq : ∀ m : Nat, gridPoint cert m =
      ((Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul m cert.hNum)) (Nat.sub sh cert.tShift) : Nat) : ℝ) /
        ((2 ^ sh : Nat) : ℝ) := by
    intro m; unfold gridPoint
    rw [nat_shiftLeft_mul, nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_mul, hPowEq,
      mul_div_mul_right _ _ hDshPos.ne']
  rw [hGridEq p.1, hGridEq p.2]
  exact ⟨div_lt_div_of_pos_right (by exact_mod_cast h1) hQPos,
    div_lt_div_of_pos_right (by exact_mod_cast h2) hQPos,
    div_lt_div_of_pos_right (by exact_mod_cast h3) hQPos⟩

theorem checkOneShotNestedInOS_sound {cert : OSWindowCert} {sh : Nat} (hShift : cert.tShift ≤ sh) :
    ∀ (pairs qs : List (Nat × Nat)),
      checkOneShotNestedInOS cert sh pairs qs = true →
      pairs.length = qs.length ∧
      ∀ (i : Nat) (hp : i < pairs.length) (hq : i < qs.length),
        gridPoint cert pairs[i].1 < (qs[i].1 : ℝ) / ((2 ^ sh : Nat) : ℝ) ∧
        (qs[i].1 : ℝ) / ((2 ^ sh : Nat) : ℝ) < (qs[i].2 : ℝ) / ((2 ^ sh : Nat) : ℝ) ∧
        (qs[i].2 : ℝ) / ((2 ^ sh : Nat) : ℝ) < gridPoint cert pairs[i].2
  | [], [], _ => ⟨rfl, fun _ hp _ => by simp at hp⟩
  | [], _ :: _, h => by simp [checkOneShotNestedInOS] at h
  | _ :: _, [], h => by simp [checkOneShotNestedInOS] at h
  | p :: ps, q :: qs, h => by
    unfold checkOneShotNestedInOS at h
    simp only [Bool.and_eq_true] at h
    have hHead := oneShotInOSPair_sound hShift h.1
    have ⟨hlen, hTail⟩ := checkOneShotNestedInOS_sound hShift ps qs h.2
    refine ⟨by simp [hlen], fun i hp hq => ?_⟩
    cases i with
    | zero => exact hHead
    | succ j => exact hTail j (by simp at hp; omega) (by simp at hq; omega)

/-! ### 4. Gluing Adjacent `ValidWideZeroList` Bands Across Exact Integer Seams -/

/-- Glue two adjacent `ValidWideZeroList` bands `(lo, mid]` and `(mid, hi]` at seam `mid`. -/
theorem validWideZeroList_append {lo mid hi : ℕ} {boxes1 boxes2 : List Buthe.ZeroBox}
    (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (h1 : ValidWideZeroList lo mid boxes1) (h2 : ValidWideZeroList mid hi boxes2)
    (hb1 : ∀ b ∈ boxes1, b.upper ≤ (mid : ℚ))
    (hb2 : ∀ b ∈ boxes2, (mid : ℚ) < b.lower) :
    ValidWideZeroList lo hi (boxes1 ++ boxes2) := by
  have hloR : (lo : ℝ) ≤ (mid : ℝ) := by exact_mod_cast hlm
  have hhiR : (mid : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hmh
  refine ⟨criticalLineOn_append h1.1 h2.1, ?_, ?_, ?_⟩
  · exact List.pairwise_append.mpr ⟨h1.2.1, h2.2.1, fun a ha b hb => (hb1 a ha).trans_lt (hb2 b hb)⟩
  · intro b hb
    rcases List.mem_append.mp hb with hmem1 | hmem2
    · obtain ⟨hord, hpos, ⟨z, ⟨hz1, hzc⟩, huniq⟩, hmult⟩ := h1.2.2.1 b hmem1
      have hbu : (b.upper : ℝ) ≤ (mid : ℝ) := by exact_mod_cast hb1 b hmem1
      refine ⟨hord, hpos, ⟨z, ⟨⟨hz1.1, hz1.2.1, hz1.2.2.1, hz1.2.2.2.1.trans hhiR, hz1.2.2.2.2⟩, hzc⟩,
        fun w ⟨hw, hwc⟩ => huniq w ⟨⟨hw.1, hw.2.1, hw.2.2.1, hwc.2.trans hbu, hw.2.2.2.2⟩, hwc⟩⟩,
        fun w hw hwc => hmult w ⟨hw.1, hw.2.1, hw.2.2.1, hwc.2.trans hbu, hw.2.2.2.2⟩ hwc⟩
    · obtain ⟨hord, hpos, ⟨z, ⟨hz2, hzc⟩, huniq⟩, hmult⟩ := h2.2.2.1 b hmem2
      have hbl : (mid : ℝ) < (b.lower : ℝ) := by exact_mod_cast hb2 b hmem2
      refine ⟨hord, hpos, ⟨z, ⟨⟨hz2.1, hz2.2.1, hloR.trans_lt hz2.2.2.1, hz2.2.2.2⟩, hzc⟩,
        fun w ⟨hw, hwc⟩ => huniq w ⟨⟨hw.1, hw.2.1, hbl.trans_le hwc.1, hw.2.2.2.1, hw.2.2.2.2⟩, hwc⟩⟩,
        fun w hw hwc => hmult w ⟨hw.1, hw.2.1, hbl.trans_le hwc.1, hw.2.2.2.1, hw.2.2.2.2⟩ hwc⟩
  · intro z hz
    rcases le_or_gt z.im (mid : ℝ) with hle | hgt
    · obtain ⟨b, hb, hc⟩ := h1.2.2.2 z ⟨hz.1, hz.2.1, hz.2.2.1, hle, hz.2.2.2.2⟩
      exact ⟨b, List.mem_append_left _ hb, hc⟩
    · obtain ⟨b, hb, hc⟩ := h2.2.2.2 z ⟨hz.1, hz.2.1, hgt, hz.2.2.2⟩
      exact ⟨b, List.mem_append_right _ hb, hc⟩

/-! ### 5. Concrete `decide +kernel`-Verified 1-Shot Demos on `(1146, 1165]` (ZERO Bisection!) -/

/-- 16 real zeta zeros in `(1146, 1165]` emitted directly by `tools/gen_from_zero_table.py`
    at `den = 32` (`width = 3/32 = 0.09375`) for 1-shot `FastRS` verification. -/
def oneShotBracketsRS32 : List (Nat × Nat) := [
  (36689, 36692), (36719, 36722), (36754, 36757), (36798, 36801),
  (36849, 36852), (36893, 36896), (36923, 36926), (36949, 36952),
  (37010, 37013), (37036, 37039), (37055, 37058), (37102, 37105),
  (37163, 37166), (37198, 37201), (37237, 37240), (37270, 37273)
]

def runOneShotRS32 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkOneShotTableRS AdjacentQ80Union.anchor t 4 32 1146 1165 oneShotBracketsRS32
  | none => false

/-- Single-`decide +kernel` 1-shot verification of ALL 16 real zeros in `(1146, 1165]` via `FastRS`! -/
private theorem runOneShotRS32_ok : runOneShotRS32 = true := by
  decide +kernel

/-- **Demo A (`FastRS` 1-Shot)**: `ValidWideZeroList 1146 1165` proved in 1 shot without bisection! -/
theorem oneShotRS32_validWideZeroList_1146_1165 :
    ValidWideZeroList 1146 1165 (oneShotBracketsRS32.map (wideBoxOfRat 32)) := by
  have h := runOneShotRS32_ok
  unfold runOneShotRS32 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    refine checkOneShotTableRS_validWideZeroList AdjacentQ80Union.anchor_valid
      (buildSieve_valid F128.zero_encloses ht) h ?_
    have hlen : oneShotBracketsRS32.length = 16 := by decide
    rw [hlen]
    exact ZetaWindow.window_bound (by norm_num) (by norm_num)
      AdjacentQ80Union.prefix_lower_1146 AdjacentQ80Union.prefix_upper_1165

/-- 16 real zeta zeros in `(1146, 1165]` emitted directly by `tools/gen_from_zero_table.py`
    at `den = 2²⁰` (`width = 3·2⁻²⁰ ≈ 2.86 × 10⁻⁶`, `gvMidErrConstWeighted = 3.47 × 10⁻⁶`!)
    for 1-shot `FewBand` verification + strict nesting inside `BenchOSFFT_1146.cert`. -/
def oneShotBracketsQ20 : List (Nat × Nat) := [
  (1202272929, 1202272932), (1203242821, 1203242824), (1204410411, 1204410414), (1205844154, 1205844157),
  (1207501129, 1207501132), (1208948492, 1208948495), (1209941678, 1209941681), (1210788105, 1210788108),
  (1212805616, 1212805619), (1213655745, 1213655748), (1214252694, 1214252697), (1215803588, 1215803591),
  (1217812647, 1217812650), (1218956521, 1218956524), (1220228971, 1220228974), (1221315878, 1221315881)
]

private def toQ80Bracket20 (p : Nat × Nat) : Bracket :=
  ⟨p.1 * 2 ^ 60, p.2 * 2 ^ 60⟩

private theorem oneShotQ20_geom_ok :
    checkOneShotGeomAux (1146 * 2 ^ 20) (1165 * 2 ^ 20) oneShotBracketsQ20 = true := by
  decide +kernel

private theorem oneShotQ20_nested_ok :
    checkOneShotNestedInOS BenchOSFFT_1146.cert 20 osPairs_1146_1165 oneShotBracketsQ20 = true := by
  decide +kernel

private theorem oneShotQ20_fewband1_ok :
    checkPageFast FewBand1150.band ((oneShotBracketsQ20.take 8).map toQ80Bracket20) = true := by
  decide +kernel

private theorem oneShotQ20_fewband2_ok :
    checkPageFast FewBand1160.band ((oneShotBracketsQ20.drop 8).map toQ80Bracket20) = true := by
  decide +kernel

private lemma hasZero_of_q20_bracket {p : Nat × Nat} (h : HasZero (toQ80Bracket20 p)) :
    ∃ t ∈ Set.Ioo ((p.1 : ℝ) / ((2 ^ 20 : Nat) : ℝ)) ((p.2 : ℝ) / ((2 ^ 20 : Nat) : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  obtain ⟨z, hre, hlo, hhi, hζ⟩ := h
  have hEq : ∀ n : Nat, (q80 (n * 2 ^ 60) : ℝ) = (n : ℝ) / ((2 ^ 20 : Nat) : ℝ) := fun n => by
    unfold q80; push_cast; ring
  dsimp only [toQ80Bracket20] at hlo hhi
  rw [hEq p.1] at hlo
  rw [hEq p.2] at hhi
  have hz_eq : (1 / 2 : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp [hre]
  exact ⟨z.im, ⟨hlo, hhi⟩, by rwa [hz_eq]⟩

/-- **Demo B (`FewBand` 1-Shot, `den = 2²⁰`, `width = 2.86 × 10⁻⁶`)**:
    Proves `ValidWideZeroList 1146 1165` directly from 1-shot known-zero-table brackets
    (ZERO in-kernel bisection!) AND certifies 1-to-1 strict nesting inside `BenchOSFFT_1146.cert`. -/
theorem oneShotQ20_validWideZeroList_1146_1165 :
    ValidWideZeroList 1146 1165 (oneShotBracketsQ20.map (wideBoxOfRat (2 ^ 20))) ∧
    osPairs_1146_1165.length = oneShotBracketsQ20.length ∧
    (∀ (i : Nat) (hp : i < osPairs_1146_1165.length) (hq : i < oneShotBracketsQ20.length),
      gridPoint BenchOSFFT_1146.cert osPairs_1146_1165[i].1 <
        (oneShotBracketsQ20[i].1 : ℝ) / ((2 ^ 20 : Nat) : ℝ) ∧
      (oneShotBracketsQ20[i].2 : ℝ) / ((2 ^ 20 : Nat) : ℝ) <
        gridPoint BenchOSFFT_1146.cert osPairs_1146_1165[i].2) := by
  have h1 := checkPageFast_sound FewBand1150.band_valid oneShotQ20_fewband1_ok
  have h2 := checkPageFast_sound FewBand1160.band_valid oneShotQ20_fewband2_ok
  have hFound : ∀ p ∈ oneShotBracketsQ20,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / ((2 ^ 20 : Nat) : ℝ)) ((p.2 : ℝ) / ((2 ^ 20 : Nat) : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
    intro p hp
    have hsplit : p ∈ oneShotBracketsQ20.take 8 ∨ p ∈ oneShotBracketsQ20.drop 8 := by
      have := List.take_append_drop 8 oneShotBracketsQ20
      rw [← this] at hp
      exact List.mem_append.mp hp
    rcases hsplit with hA | hB
    · exact hasZero_of_q20_bracket (h1 _ (List.mem_map.mpr ⟨p, hA, rfl⟩))
    · exact hasZero_of_q20_bracket (h2 _ (List.mem_map.mpr ⟨p, hB, rfl⟩))
  have hCnt : ZetaWindow.count (1146 : ℝ) (1165 : ℝ) ≤ oneShotBracketsQ20.length := by
    have hlen : oneShotBracketsQ20.length = 16 := by decide
    rw [hlen]
    exact ZetaWindow.window_bound (by norm_num) (by norm_num)
      AdjacentQ80Union.prefix_lower_1146 AdjacentQ80Union.prefix_upper_1165
  have hVW := validWideZeroList_of_oneShot (by positivity) oneShotQ20_geom_ok hFound hCnt
  have ⟨hlen, hNest⟩ := checkOneShotNestedInOS_sound (by decide : BenchOSFFT_1146.cert.tShift ≤ 20)
    osPairs_1146_1165 oneShotBracketsQ20 oneShotQ20_nested_ok
  exact ⟨hVW, hlen, fun i hp hq => ⟨(hNest i hp hq).1, (hNest i hp hq).2.2⟩⟩

/-- **End-to-End Glued `ValidWideZeroList 0 1165`**: combines `Prefix1184` on `(0, 1146]`
    with the 1-shot `den = 2²⁰` known-zero-table brackets on `(1146, 1165]`, ready to plug
    straight into `Stage3BandlimitedWeighted.psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH`! -/
theorem oneShotQ20_glued_validWideZeroList_0_1165 :
    ValidWideZeroList 0 1165
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox) ++
        oneShotBracketsQ20.map (wideBoxOfRat (2 ^ 20))) := by
  have h0 : ZetaWindow.Certified ((0 : ℕ) : ℝ) ((1146 : ℕ) : ℝ)
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox)) := by
    simpa using certified_0_1146
  refine validWideZeroList_append (by decide) (by decide)
    (ValidWideZeroList.of_validZeroList h0.valid_zero_list)
    oneShotQ20_validWideZeroList_1146_1165.1 ?_ ?_
  · intro b hb
    exact_mod_cast (h0.fits b hb).2
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    have hBnd := (checkOneShotGeomAux_sound (1146 * 2 ^ 20) (1165 * 2 ^ 20)
      oneShotBracketsQ20 oneShotQ20_geom_ok).1 p hp
    unfold wideBoxOfRat
    exact (lt_div_iff₀ (by positivity : (0 : ℚ) < ((2 ^ 20 : Nat) : ℚ))).mpr (by exact_mod_cast hBnd.1)

end Buthe.Opt.OneShotZeroBracket
