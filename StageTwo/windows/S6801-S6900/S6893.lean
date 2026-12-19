import Direct300.Schedule

namespace Direct300.S6893

def slice : Slice := ⟨23940903359, 23944219661, 80248917587, 80260561536, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207269 := by decide +kernel

def plan : Schedule 23940903359 23944219661 80248917587 80260561536 :=
  .leaf slice bounds.1

end Direct300.S6893
