import Direct300.Schedule

namespace Direct300.S6477

def slice : Slice := ⟨22559475025, 22562800285, 75405034635, 75416678586, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207829 := by decide +kernel

def plan : Schedule 22559475025 22562800285 75405034635 75416678586 :=
  .leaf slice bounds.1

end Direct300.S6477
