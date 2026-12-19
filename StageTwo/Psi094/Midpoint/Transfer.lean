import Psi094.Diagnostic.Link

/-! Transfer any cost bound on a box to a bound on the individual
positive zeros it contains. Analytic multiplicities are preserved. -/
namespace Psi094.Midpoint
open Complex Buthe Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis Psi094.Tail Psi094.Diagnostic
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev Z := RiemannXiZerosIndex

def ordinate (i : Z) := (riemannXiZeros i).im

lemma covered_card {s : Finset Z} {bs : List ZeroBox}
    (hc : ∀ i ∈ s, ∃ b ∈ bs, b.contains (riemannXiZeros i))
    (hb : ∀ b ∈ bs, (s.filter fun i => b.contains (riemannXiZeros i)).card ≤ b.multiplicity) :
    s.card ≤ (bs.map fun b => b.multiplicity).sum := by
  have h := cover_charge (s:=s) (bs:=bs) (f:=fun b => (b.multiplicity:ℝ))
    hc (fun b hv => Nat.cast_le.mpr (hb b hv))
  rw [← Nat.cast_le (α:=ℝ)]
  simpa [Function.comp_def] using h

theorem transfer_aux {s : Finset Z} {bs : List ZeroBox}
    {f : ZeroBox → ℝ} {g : Z → ℝ}
    (hc : ∀ i ∈ s, ∃ b ∈ bs, b.contains (riemannXiZeros i))
    (hb : ∀ b ∈ bs, (s.filter fun i => b.contains (riemannXiZeros i)).card ≤ b.multiplicity)
    (he : s.card = (bs.map fun b => b.multiplicity).sum)
    (hf : ∀ b ∈ bs, ∀ i ∈ s, b.contains (riemannXiZeros i) → f b ≤ g i) :
    (bs.map fun b => (b.multiplicity:ℝ) * f b).sum ≤ ∑ i ∈ s, g i := by
  induction bs generalizing s with
  | nil =>
    have : s = ∅ := by simpa using he
    simp [this]
  | cons b bs ih =>
    set P := fun i => b.contains (riemannXiZeros i)
    let r := s.filter fun i => ¬ P i
    have hr : ∀ i ∈ r, ∃ c ∈ bs, c.contains (riemannXiZeros i) := by
      intro i hi
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
      obtain ⟨c,hc',hy⟩ := hc i hi
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact False.elim (hn hy)
      · exact ⟨c,hc',hy⟩
    have hv : ∀ c ∈ bs, (r.filter fun i => c.contains (riemannXiZeros i)).card ≤
        c.multiplicity := by
      intro c h
      refine le_trans (Finset.card_le_card ?_) (hb c (List.mem_cons_of_mem _ h))
      intro i hi
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hp⟩
    have h1 : (s.filter P).card ≤ b.multiplicity := hb _ List.mem_cons_self
    have h2 := covered_card hr hv
    have h3 : (s.filter P).card+r.card=s.card := Finset.card_filter_add_card_filter_not ..
    rw [List.map_cons,List.sum_cons] at he
    have eq : (s.filter P).card = b.multiplicity := by omega
    have ht := ih hr hv (by omega) (by
      intro c h i hi
      exact hf c (List.mem_cons_of_mem _ h) i (Finset.mem_filter.mp hi).1)
    have ha : (b.multiplicity:ℝ)*f b ≤ ∑ i ∈ s.filter P, g i := by
      have ht' : ∑ _i ∈ s.filter P, f b ≤ ∑ i ∈ s.filter P, g i :=
        Finset.sum_le_sum fun i hi => hf _ List.mem_cons_self i (Finset.mem_filter.mp hi).1
          (Finset.mem_filter.mp hi).2
      simpa only [Finset.sum_const,nsmul_eq_mul,eq] using ht'
    rw [List.map_cons,List.sum_cons,← Finset.sum_filter_add_sum_filter_not s P g]
    exact add_le_add ha ht

theorem transfer {A : ℕ} {bs : List ZeroBox} {f : ZeroBox → ℝ} {g : Z → ℝ}
    (hv : ValidWideZeroList 0 A bs)
    (hf : ∀ b ∈ bs, ∀ i ∈ positive A, b.contains (riemannXiZeros i) → f b ≤ g i) :
    (bs.map fun b => (b.multiplicity:ℝ) * f b).sum ≤ ∑ i ∈ positive A, g i := by
  have hband : ∀ i ∈ positive A, IsZeroInBand 0 A (riemannXiZeros i) := by
    intro i hi
    obtain ⟨hp,hh⟩ := mem_positive.mp hi
    exact ⟨riemannXiZeros_re_pos i,riemannXiZeros_re_lt_one i,by simpa using hp,
      hh,riemannXiZeros_zeta_eq_zero i⟩
  exact transfer_aux (fun i hi => hv.2.2.2 _ (hband i hi))
    (fun _ hb => box_count hv hb hband)
    (card_pos_zerosUpTo_of_validWideZeroList hv) hf

#print axioms transfer
end
end Psi094.Midpoint
