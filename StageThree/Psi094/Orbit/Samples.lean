import Psi094.Orbit.Digit

/-! The aggregate error is linear in the number of rows. The relation
to a single digit requires a cardinality check so no carry is hidden. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def signal (a : Mode) (gs : List ℕ) (t : ℝ) :=
  (gs.map fun g => tone a g t).sum

def value (l w : ℕ) := (w:ℝ) / Q48R - l

theorem packed_rows {a : Mode} {n : ℕ} {gs : List ℕ}
    (hn : n ≤ 13) (hm : ∀ g ∈ gs, Model a g (tone a g)) :
    ∃ u : ℕ → ℕ, rows a n gs = pack (2^n+2^n) u ∧
      ∀ i : ℕ, i < 2^n+2^n →
        u i ≤ gs.length * (2*Q48) ∧
        |value gs.length (u i) - signal a gs (left a n+i)| ≤ gs.length * (cost n/Q48R) := by
  induction gs with
  | nil => exact ⟨fun _ => 0,by simp [rows,pack],fun _ _ => by simp [value,signal]⟩
  | cons g gs ih =>
    have hh := hm g (List.mem_cons_self ..)
    obtain ⟨v,hv,hz⟩ := hh.row_ok hn
    obtain ⟨u,hu,hx⟩ := ih fun g hg => hm _ (List.mem_cons_of_mem _ hg)
    refine ⟨fun i => v i+u i,?_,?_⟩
    · rw [rows,nat_add_eq,hu,hv,pack_add]
    intro i hi
    have hv' := hz i hi
    have hy := hx i hi
    constructor
    · rw [List.length_cons,Nat.succ_mul,add_comm (gs.length*_)]
      exact Nat.add_le_add (hv'.digit_le (cost_limit hn) (hh.size _)) hy.1
    have hs : signal a (g::gs) (left a n+i) =
        tone a g (left a n+i) + signal a gs (left a n+i) := by
      simp only [signal,List.map_cons,List.sum_cons]
    have he : value (g::gs).length (v i+u i) = val (v i)+value gs.length (u i) := by
      simp only [value,val,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    rw [he,hs,add_sub_add_comm,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add hv' hy.2).trans (by ring_nf; exact le_rfl))

theorem accurate {a : Mode} {n i : ℕ} {gs : List ℕ}
    (hn : n ≤ 13) (hm : ∀ g ∈ gs, Model a g (tone a g))
    (hl : gs.length * (2*Q48) < 2^128) (hi : i < 2^n+2^n) :
    |value gs.length (digit (rows a n gs) i) - signal a gs (left a n+i)| ≤
      gs.length * (cost n/Q48R) := by
  obtain ⟨u,hu,hb⟩ := packed_rows hn hm
  rw [hu,read_pack (fun j hj => (hb j hj).1.trans_lt hl) hi]
  exact (hb i hi).2

#print axioms accurate
end
end Psi094.Orbit
