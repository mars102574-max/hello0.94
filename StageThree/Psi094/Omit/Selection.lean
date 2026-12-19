import Psi094.Tail.RightClosed
import Psi094.Midpoint.Lip

/-! Partial sign lists. Each interval uses one index, regardless of the
analytic order of its witness. Unmatched multiplicities and unlocated
zeros are included in the residual count. -/
namespace Psi094.Omit
open Complex Buthe Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis Psi094.Tail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

abbrev Index := RiemannXiZerosIndex

structure Selected (a b : ℕ) (xs : List ZeroBox) : Prop where
  ordered : xs.Pairwise (fun p q => p.upper < q.lower)
  units : ∀ p ∈ xs, p.multiplicity = 1
  inside : ∀ p ∈ xs, (a:ℚ) ≤ p.lower ∧ p.upper ≤ (b:ℚ)
  root : ∀ p ∈ xs, ∃ z : ℂ, IsZeroInBand a b z ∧ p.contains z

variable {a b : ℕ} {xs : List ZeroBox}

theorem mem_strip {i : Index} : i ∈ strip a b ↔
    (a:ℝ) < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (b:ℝ) := by
  rw [strip,Finset.mem_sdiff,mem_positive,mem_positive]
  exact ⟨fun h => ⟨lt_of_not_ge fun hl => h.2 ⟨h.1.1,hl⟩,h.1.2⟩,
    fun h => ⟨⟨(Nat.cast_nonneg a).trans_lt h.1,h.2⟩,fun h' => (not_le.mpr h.1) h'.2⟩⟩

theorem Selected.witness (h : Selected a b xs) (p : ZeroBox) (hp : p ∈ xs) :
    ∃ i ∈ strip a b, p.contains (riemannXiZeros i) := by
  obtain ⟨z,hz,he⟩ := h.root p hp
  have hz' := (riemannXi_eq_zero_iff hz.1 hz.2.1).mpr hz.2.2.2.2
  obtain ⟨hn,hs⟩ := riemannXi_mem_support_of_zero_w hz'
  exact ⟨⟨⟨z,hs⟩,⟨0,hn⟩⟩,mem_strip.mpr ⟨hz.2.2.1,hz.2.2.2.1⟩,he⟩

/-- Consume one occurrence per disjoint interval. The residual error is
paid for every other index, including additional copies of a selected zero. -/
theorem compare_aux {s : Finset Index} {F : Index → ℝ} {G D : ZeroBox → ℝ} {R : ℝ}
    (ho : xs.Pairwise (fun p q => p.upper < q.lower))
    (hw : ∀ p ∈ xs, ∃ i ∈ s, p.contains (riemannXiZeros i))
    (hd : ∀ p ∈ xs, ∀ i ∈ s, p.contains (riemannXiZeros i) → |F i - G p| ≤ D p)
    (hr : ∀ i ∈ s, |F i| ≤ R) :
    xs.length ≤ s.card ∧
    |(∑ i ∈ s, F i) - (xs.map G).sum| ≤ (xs.map D).sum + (↑(s.card-xs.length):ℝ)*R := by
  induction xs generalizing s with
  | nil =>
    simp only [List.length_nil,Nat.zero_le,List.map_nil,List.sum_nil,sub_zero,
      Nat.sub_zero,zero_add,true_and]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hr)
  | cons p ps ih =>
    obtain ⟨i,hi,hp⟩ := hw p List.mem_cons_self
    obtain ⟨hbefore,htail⟩ := List.pairwise_cons.mp ho
    have hw' : ∀ q ∈ ps, ∃ j ∈ s.erase i, q.contains (riemannXiZeros j) := by
      intro q hq
      obtain ⟨j,hj,hqj⟩ := hw q (List.mem_cons_of_mem p hq)
      refine ⟨j,Finset.mem_erase.mpr ⟨?_,hj⟩,hqj⟩
      rintro rfl
      have hh : (p.upper:ℝ) < q.lower := by exact_mod_cast hbefore q hq
      exact (not_le.mpr hh) (hqj.1.trans hp.2)
    have hh := ih htail hw'
      (fun q hq j hj => hd q (List.mem_cons_of_mem p hq) j (Finset.mem_of_mem_erase hj))
      (fun j hj => hr j (Finset.mem_of_mem_erase hj))
    have hcount := Finset.card_erase_add_one hi
    have hle := hh.1
    refine ⟨by rw [List.length_cons];omega,?_⟩
    rw [← Finset.add_sum_erase _ _ hi, List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons,add_sub_add_comm,List.length_cons,
      show s.card-(ps.length+1) = (s.erase i).card-ps.length by omega,add_assoc]
    exact (abs_add_le _ _).trans (add_le_add (hd p List.mem_cons_self i hi hp) hh.2)

theorem Selected.le_count (h : Selected a b xs) (hab : a ≤ b) :
    xs.length ≤ Buthe.StageTwo.ZetaWindow.count a b := by
  rw [← strip_eq_count hab]
  exact (compare_aux (F:=fun _ => 0) (G:=fun _ => 0) (D:=fun _ => 0) (R:=0)
    h.ordered h.witness (by intros;simp) (by intros;simp)).1

#print axioms Selected.witness
#print axioms compare_aux
#print axioms Selected.le_count
end
end Psi094.Omit
