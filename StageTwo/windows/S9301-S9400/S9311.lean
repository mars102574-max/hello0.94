import Direct300.Schedule

namespace Direct300.S9311

def slice : Slice := ⟨31905428047, 31908701736, 108403987250, 108415631202, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204606 := by decide +kernel

def plan : Schedule 31905428047 31908701736 108403987250 108415631202 :=
  .leaf slice bounds.1

end Direct300.S9311
