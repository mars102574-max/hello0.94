import Direct300.Schedule

namespace Direct300.S8412

def slice : Slice := ⟨28956078634, 28959366592, 97936076737, 97947720686, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205498 := by decide +kernel

def plan : Schedule 28956078634 28959366592 97936076737 97947720686 :=
  .leaf slice bounds.1

end Direct300.S8412
