import Direct300.Schedule

namespace Direct300.S4603

def slice : Slice := ⟨16283949640, 16287324903, 53584273450, 53595917399, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210954 := by decide +kernel

def plan : Schedule 16283949640 16287324903 53584273450 53595917399 :=
  .leaf slice bounds.1

end Direct300.S4603
