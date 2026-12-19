import Direct300.Schedule

namespace Direct300.S9278

def slice : Slice := ⟨31797387894, 31800662079, 108019736920, 108031380869, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204637 := by decide +kernel

def plan : Schedule 31797387894 31800662079 108019736920 108031380869 :=
  .leaf slice bounds.1

end Direct300.S9278
