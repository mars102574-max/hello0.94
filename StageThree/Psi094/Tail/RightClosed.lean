import Psi094.Tail.Count

/-! Right-closed strip counts agree with the indexed family in the explicit
formula, even if a zero lies exactly on either boundary. -/
namespace Psi094.Tail
open Complex Buthe Buthe.StageTwo
open Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis
set_option autoImplicit false
set_option maxHeartbeats 1250000

private theorem right_gap (t : ℝ) (xs : Finset ℝ) :
    ∃ u : ℝ, t < u ∧ u ≤ t+1 ∧ ∀ a ∈ xs, t < a → u < a := by
  classical
  induction xs using Finset.induction_on with
  | empty => exact ⟨t+1,by linarith,le_rfl,by simp⟩
  | @insert a xs ha ih =>
    obtain ⟨s,ht,hb,hs⟩ := ih
    by_cases h : t < a
    · refine ⟨min ((t+a)/2) s, lt_min (by linarith) ht,(min_le_right _ _).trans hb,?_⟩
      intro b hx hh
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (hs b hx hh)
    · refine ⟨s,ht,hb,?_⟩
      intro b hx hh
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact False.elim (h hh)
      · exact hs b hx hh

theorem positive_count (t : ℕ) :
    (positive t).card = ZetaWindow.count 0 t := by
  classical
  let xs := ((ZetaWindow.occurrences t ((t:ℝ)+1)).map Complex.im).toFinset
  let ys := (positive (t+1)).image (fun i => (riemannXiZeros i).im)
  obtain ⟨u,htu,hu,hg⟩ := right_gap (t:ℝ) (xs ∪ ys)
  have ht := Nat.cast_nonneg (α:=ℝ) t
  have hi : (↑(positive t) : Set RiemannXiZerosIndex) =
      {i : RiemannXiZerosIndex | 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < u} := by
    ext i
    change i ∈ positive t ↔ _
    rw [mem_positive,Set.mem_setOf_eq]
    refine ⟨fun h => ⟨h.1,h.2.trans_lt htu⟩, fun h => ⟨h.1,?_⟩⟩
    by_contra! hv
    have hp : i ∈ positive (t+1) := mem_positive.mpr ⟨h.1,by push_cast;exact h.2.le.trans hu⟩
    exact h.2.asymm (hg _ (Finset.mem_union_right xs (Finset.mem_image_of_mem _ hp)) hv)
  have hn := ncard_Ioo_eq_N (ht.trans_lt htu)
  rw [← hi,Set.ncard_coe_finset] at hn
  have hempty : ZetaWindow.occurrences t u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have h := ZetaWindow.mem_occurrences.mp hz
    have hx : z.im ∈ xs := List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨z,ZetaWindow.mem_occurrences.mpr (h.mono le_rfl hu),rfl⟩)
    exact (not_lt.mpr h.2.2.2.1) (hg _ (Finset.mem_union_left ys hx) h.2.2.1)
  have hc := ZetaWindow.count_append ht htu.le
  have hz : ZetaWindow.count t u = 0 := by simp [ZetaWindow.count,hempty]
  rw [hz,add_zero] at hc
  have hr := ZetaWindow.open_prefix_le_count u
  rw [← hc] at hr
  exact_mod_cast hn.trans (le_antisymm hr (ZetaWindow.count_prefix_le_N htu))

theorem strip_eq_count {a b : ℕ} (h : a ≤ b) :
    (strip a b).card = ZetaWindow.count a b := by
  rw [strip, Finset.card_sdiff_of_subset (positive_mono h), positive_count, positive_count,
    ← ZetaWindow.count_append (Nat.cast_nonneg a) (show (a:ℝ) ≤ b by exact_mod_cast h)]
  omega

#print axioms positive_count
#print axioms strip_eq_count
end Psi094.Tail

