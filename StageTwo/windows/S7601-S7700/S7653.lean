import Direct300.Schedule

namespace Direct300.S7653

def slice : Slice := ⟨26455513862, 26458815219, 89098319135, 89109963086, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206335 := by decide +kernel

def plan : Schedule 26455513862 26458815219 89098319135 89109963086 :=
  .leaf slice bounds.1

end Direct300.S7653
