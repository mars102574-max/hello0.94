import Direct300.Schedule

namespace Direct300.S5107

def slice : Slice := ⟨17981144655, 17984504551, 59452823950, 59464467899, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209994 := by decide +kernel

def plan : Schedule 17981144655 17984504551 59452823950 59464467899 :=
  .leaf slice bounds.1

end Direct300.S5107
