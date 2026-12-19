module

public import OAI.NumberTheory.Transcendence.Tensor.Price

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

structure Fan (n : ℕ) where
  x : Plane
  y : Plane
  x_ne_zero : x ≠ 0
  diff_ne (r : ℝ) : y - r • x ≠ 0
  cut : Fin (n+1) → ℝ
  mono : Monotone cut

namespace Fan
variable {n : ℕ} (f : Fan n)

inductive Bin (n : ℕ) where
  | back | low | mid (i : Fin n) | high
  deriving DecidableEq, Inhabited

namespace Bin

def rank : Bin n → ℕ
  | back => 0
  | low => 1
  | mid i => i.val + 2
  | high => n + 2

lemma rank_lt (i : Bin n) : i.rank < n + 3 := by
  cases i <;> simp [rank]

lemma rank_injective : Function.Injective (Bin.rank (n := n)) := by
  intro i j
  cases i <;> cases j <;> simp [rank] <;> omega

lemma exists_rank (k : ℕ) (hk : k < n + 3) :
    ∃ i : Bin n, i.rank = k := by
  match k with
  | 0 => exact ⟨.back, rfl⟩
  | 1 => exact ⟨.low, rfl⟩
  | k + 2 =>
    by_cases h : k < n
    · exact ⟨.mid ⟨k,h⟩, rfl⟩
    · exact ⟨.high, by rw [rank]; omega⟩

def equiv : Bin n ≃ Fin (n+3) :=
  Equiv.ofBijective (fun i => ⟨i.rank, i.rank_lt⟩) (by
    constructor
    · intro _ _ e; exact rank_injective (congrArg Fin.val e)
    · rintro ⟨k,hk⟩; obtain ⟨i,rfl⟩ := exists_rank k hk; exact ⟨i,rfl⟩)

instance : Fintype (Bin n) := Fintype.ofEquiv _ equiv.symm

@[simp]
theorem card : Fintype.card (Bin n) = n+3 := by
  rw [Fintype.card_congr equiv, Fintype.card_fin]

end Bin

def inside : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ < 0}
  | .low => {P | 0 < ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ < f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 < ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ < ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ < f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 < ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ < ⟪f.y, P⟫}

def cover : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ ≤ 0}
  | .low => {P | 0 ≤ ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ ≤ f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ ≤ f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫}

end Fan
end OAI.NumberTheory.ExtendedRiemannHypothesis
