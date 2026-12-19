import Psi094.Tail.Counts
import Psi094.Diagnostic.GridReview

/-! Fill in the count premise in the earlier grid diagnostic using only Lean.
    A box is charged once per analytic multiplicity. Box end points are never
    assumed to lie inside the strip. -/

namespace Psi094.Diagnostic
open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.OAIRHBridge OAI.NumberTheory.ExtendedRiemannHypothesis
open Psi094.Tail GridReview
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

/-- The number of distinct indices for a zero equals its analytic multiplicity. -/
theorem box_count {H : ℕ} {bs : List ZeroBox} (hv : ValidWideZeroList 0 H bs)
    {b : ZeroBox} (hb : b ∈ bs) {s : Finset RiemannXiZerosIndex}
    (hs : ∀ i ∈ s, IsZeroInBand 0 H (riemannXiZeros i)) :
    (s.filter fun i => b.contains (riemannXiZeros i)).card ≤ b.multiplicity := by
  have hbox := hv.2.2.1 b hb
  obtain ⟨z, ⟨hband, hc⟩, hu⟩ := hbox.2.2.1
  have hsub : (↑(s.filter fun i => b.contains (riemannXiZeros i)) :
        Set RiemannXiZerosIndex) ⊆ {i | riemannXiZeros i = z} := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    exact hu _ ⟨hs i h1, h2⟩
  have hordζ : analyticOrderAt riemannZeta z = b.multiplicity :=
    hbox.2.2.2 _ hband hc
  have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hAnζ : AnalyticAt ℂ riemannZeta z :=
    hOpen.analyticAt (isOpen_compl_singleton.mem_nhds (fun h1 => by
      have hre1 : z.re = 1 := by rw [Set.mem_singleton_iff.mp h1]; simp
      linarith [hband.2.1]))
  have hmer : meromorphicOrderAt riemannXi z = (b.multiplicity : ℤ) := by
    rw [meromorphicOrderAt_riemannXi_eq_riemannZeta hband.1 hband.2.1,
        hAnζ.meromorphicOrderAt_eq, hordζ]
    simp
  have hcard := Set.ncard_le_ncard hsub (finite_setOf_riemannXiZeros_eq z)
  rw [Set.ncard_coe_finset, ncard_setOf_riemannXiZeros_eq, Set.top_eq_univ,
      MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ _), hmer] at hcard
  simpa using hcard

theorem cover_charge {s : Finset RiemannXiZerosIndex}
    {bs : List ZeroBox} {f : ZeroBox → ℝ}
    (hs : ∀ i ∈ s, ∃ b ∈ bs, b.contains (riemannXiZeros i))
    (hf : ∀ b ∈ bs, ((s.filter fun i => b.contains (riemannXiZeros i)).card : ℝ) ≤ f b) :
    (s.card : ℝ) ≤ (bs.map f).sum := by
  induction bs generalizing s with
  | nil =>
    have : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨b, hb, _⟩ := hs i hi
      exact List.not_mem_nil hb
    simp [this]
  | cons b bs ih =>
    set P := fun i => b.contains (riemannXiZeros i)
    let r := s.filter fun i => ¬ P i
    have hr : ∀ i ∈ r, ∃ c ∈ bs, c.contains (riemannXiZeros i) := by
      intro i hi
      obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
      obtain ⟨c, hc, hy⟩ := hs i hi
      rcases List.mem_cons.mp hc with rfl | hc
      · exact False.elim (hn hy)
      · exact ⟨c, hc, hy⟩
    have ht := ih hr (by
      intro c hc
      refine le_trans ?_ (hf c (List.mem_cons_of_mem _ hc))
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hp⟩)
    have eq : (s.filter P).card + r.card = s.card := Finset.card_filter_add_card_filter_not ..
    rw [List.map_cons, List.sum_cons, ← eq, Nat.cast_add]
    exact add_le_add (hf b List.mem_cons_self) ht

theorem necessary_count {H : ℕ} {bs : List ZeroBox}
    (hlo : 20000000000 ≤ (H : ℝ)) (hv : ValidWideZeroList 0 H bs) :
    17033055755 ≤ (bs.map intersectWeight).sum := by
  let s := strip 10000000000 15000000000
  have hband : ∀ i ∈ s, IsZeroInBand 0 H (riemannXiZeros i) := by
    intro i hi
    obtain ⟨hp,hh⟩ := mem_positive.mp (Finset.mem_sdiff.mp hi).1
    exact ⟨riemannXiZeros_re_pos i, riemannXiZeros_re_lt_one i, by simpa using hp,
           by norm_num at hh; linarith, riemannXiZeros_zeta_eq_zero i⟩
  have hc : 17033055755 ≤ s.card := Numbers.span10000000000_15000000000.1
  refine le_trans (show (17033055755 : ℝ) ≤ s.card by exact_mod_cast hc)
    (cover_charge (s := s) (fun i hi => hv.2.2.2 _ (hband i hi)) ?_)
  intro b hb
  unfold intersectWeight
  split
  · exact Nat.cast_le.mpr (box_count hv hb hband)
  · rename_i h
    have e : (s.filter fun i => b.contains (riemannXiZeros i)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hp,hu⟩ := mem_positive.mp h1
      have hl : (10000000000:ℝ) < (riemannXiZeros i).im := by
        by_contra! hy
        exact h2 (mem_positive.mpr ⟨hp, by simpa using hy⟩)
      norm_num at hu
      apply h
      constructor
      · exact_mod_cast hc.1.trans hu
      · exact_mod_cast hl.le.trans hc.2
    simp [e]

#print axioms necessary_count
end
end Psi094.Diagnostic
