import Buthe.StageOne.LowBound
open Buthe.StageOne Buthe.StageTwo

-- Closed real cuts include the endpoints exactly and exclude strict gaps.
example : (sqrt (ExpSeries.embed (natural 16))).boundedBy 4 := by
  refine ⟨by decide +kernel,fun _ => ?_⟩
  change rat (natural 16) ≤ (4:Rat)*4
  rw [rat_natural]; decide +kernel
example : ¬ (sqrt (ExpSeries.embed (natural 16))).boundedBy 3 := by
  intro h
  have bad := h.2 0
  exact (by decide +kernel : ¬rat (natural 16) ≤ (3:Rat)*3) bad
example : floor (ExpSeries.embed ⟨23,2,by decide⟩) = 11 := by
  let x := ExpSeries.embed (⟨23,2,by decide⟩ : PosRat)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro high
    have h := (floor_spec x).1 0
    change (floor x : Rat) ≤ 23/2 at h
    have hb := Rat.natCast_le_natCast.mpr (show 12 ≤ floor x from high)
    change (12:Rat) ≤ (floor x:Rat) at hb
    grind only
  · apply (floor_spec x).2
    intro i
    change (11:Rat) ≤ 23/2
    decide +kernel
example : floor (ExpSeries.embed (natural 10000000)) = 10000000 := by
  let x := ExpSeries.embed (natural 10000000)
  apply Nat.le_antisymm
  · have h := (floor_spec x).1 0
    change (floor x:Rat) ≤ rat (natural 10000000) at h
    rw [rat_natural] at h
    exact Rat.natCast_le_natCast.mp h
  · apply (floor_spec x).2
    intro i
    change (10000000:Rat) ≤ rat (natural 10000000)
    rw [rat_natural]; exact Rat.le_refl

-- A concrete in-range argument instantiates the full statement.
example : let x := ExpSeries.embed (natural 12)
    absDiff (psi x) x ≤ mulPositive (47/50) (by decide +kernel) (sqrt x) := by
  intro x
  apply psi_bound_11_10000000
  · refine ⟨0,?_⟩; change (11:Rat) < rat (natural 12); decide +kernel
  · intro i; change rat (natural 12) ≤ (10000000:Rat); decide +kernel
