import Direct300.Schedule

namespace Direct300.S8431

def slice : Slice := ⟨29018546966, 29021834605, 98157311775, 98168955723, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205478 := by decide +kernel

def plan : Schedule 29018546966 29021834605 98157311775 98168955723 :=
  .leaf slice bounds.1

end Direct300.S8431
