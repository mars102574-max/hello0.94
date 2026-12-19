import Direct300.Schedule

namespace Direct300.S9277

def slice : Slice := ⟨31794113694, 31797387894, 108008092971, 108019736920, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204638 := by decide +kernel

def plan : Schedule 31794113694 31797387894 108008092971 108019736920 :=
  .leaf slice bounds.1

end Direct300.S9277
