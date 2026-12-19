import Direct300.Schedule

namespace Direct300.S5761

def slice : Slice := ⟨20172628276, 20175970522, 67067966861, 67079610812, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208891 := by decide +kernel

def plan : Schedule 20172628276 20175970522 67067966861 67079610812 :=
  .leaf slice bounds.1

end Direct300.S5761
