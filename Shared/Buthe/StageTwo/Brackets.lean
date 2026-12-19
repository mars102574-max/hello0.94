import Buthe.StageTwo.Multiplicity

namespace Buthe.StageTwo

structure Bracket where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def checkBrackets (left right : Nat) : List Bracket → Bool
  | [] => true
  | b :: bs =>
    decide (left < b.lo ∧ b.lo < b.hi ∧ b.hi ≤ b.lo + 2^16 ∧ b.hi < right)
      && checkBrackets b.hi right bs

structure BracketsValid (left right : Nat) (boxes : List Bracket) : Prop where
  bounds : ∀ b ∈ boxes, left < b.lo ∧ b.lo < b.hi ∧ b.hi ≤ b.lo + 2^16 ∧ b.hi < right
  apart : boxes.Pairwise fun b c => b.hi < c.lo

private theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · cases h
  · cases h
  · cases h
  · exact ⟨rfl, rfl⟩

theorem checkBrackets_sound {left right : Nat} {boxes : List Bracket}
    (ok : checkBrackets left right boxes = true) : BracketsValid left right boxes := by
  induction boxes generalizing left with
  | nil =>
    refine ⟨?_, .nil⟩
    intro _ h
    cases h
  | cons b bs ih =>
    have step := both ok
    have hb := of_decide_eq_true step.1
    have rest := ih step.2
    refine ⟨?_, .cons (fun c hc => (rest.bounds c hc).1) rest.apart⟩
    intro c hc
    cases hc with
    | head => exact hb
    | tail _ hy =>
      obtain ⟨lo, widthPos, width, hi⟩ := rest.bounds c hy
      exact ⟨Nat.lt_trans hb.1 (Nat.lt_trans hb.2.1 lo), widthPos, width, hi⟩

theorem isolate_checked_brackets {inside : Bracket → Point → Prop} {onLine : Point → Prop}
    {boxes : List Bracket} {roots : List Point} {left right : Nat}
    (geometry : checkBrackets left right boxes = true)
    (heightOrder : ∀ b c : Bracket, b.hi < c.lo → ∀ z, inside b z → inside c z → False)
    (witness : ∀ b ∈ boxes, ∃ z, z ∈ roots ∧ inside b z ∧ onLine z)
    (count : roots.length ≤ boxes.length) : Isolated inside onLine boxes roots :=
  isolate_of_upper_bound ((checkBrackets_sound geometry).apart.imp (fun h => heightOrder _ _ h))
    witness count

end Buthe.StageTwo
