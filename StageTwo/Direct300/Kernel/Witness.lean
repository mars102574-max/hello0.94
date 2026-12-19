import Direct300.Kernel.Euler

namespace Direct300.Kernel
open Psi094.Shard
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Hit where
  x : ℕ
  neg : Bool
  euler : Bool
  deriving Repr, Inhabited

def Hit.check (h : Hit) : Bool :=
  (if h.euler then em h.x else rs h.x) == some h.neg

theorem Hit.sound {h : Hit} (ok : h.check = true) : Batch9400.signed (h.x,h.neg) := by
  rw [Hit.check,beq_iff_eq] at ok
  split at ok
  · exact em_sound ok
  · exact rs_sound ok

structure Bracket where
  left : Hit
  right : Hit
  deriving Repr, Inhabited

def Bracket.row (p : Bracket) : ℕ × ℕ := (p.left.x,p.right.x)
def Bracket.valid (p : Bracket) : Bool :=
  0 < p.left.x && p.left.x < p.right.x && p.left.neg != p.right.neg

def Bracket.check (p : Bracket) : Bool := p.valid && p.left.check && p.right.check

theorem Bracket.root {p : Bracket} (v : p.valid = true)
    (l : Batch9400.signed (p.left.x,p.left.neg))
    (r : Batch9400.signed (p.right.x,p.right.neg)) : Psi094.EM.HasRoot p.row := by
  have h : ∀ q ∈ [(p.left.x,p.left.neg),(p.right.x,p.right.neg)], Batch9400.signed q := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact l
    · exact r
  refine Batch9400.roots (rs:=[p.row]) h ?_ _ (by simp)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at v
  rcases v with ⟨⟨hp,ho⟩,hne⟩
  cases hl : p.left.neg <;> cases hr : p.right.neg <;>
    simp [Batch9400.hasPair,row,Nat.blt_eq,hp,ho,hl,hr] at hne ⊢

theorem Bracket.sound {p : Bracket} (ok : p.check = true) : Psi094.EM.HasRoot p.row := by
  simp only [check,Bool.and_eq_true] at ok
  exact root ok.1.1 (Hit.sound ok.1.2) (Hit.sound ok.2)

def data (ps : List Bracket) := ps.map Bracket.row
def validRows (a b : ℕ) (ps : List Bracket) : Bool :=
  a ≤ b && inside (a*unit) (b*unit) (data ps) && ps.all Bracket.check

theorem rows_sound {a b : ℕ} {ps : List Bracket} (ok : validRows a b ps = true) :
    Sheet a b (data ps).length (span (data ps)) (data ps) := by
  simp only [validRows,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,?_,rfl,rfl⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact Bracket.sound (List.all_eq_true.mp ok.2 q hq)

end Direct300.Kernel
