import Direct300.Schedule

namespace Direct300.S4778

def slice : Slice := ⟨16874135898, 16877505627, 55621964594, 55633608544, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210609 := by decide +kernel

def plan : Schedule 16874135898 16877505627 55621964594 55633608544 :=
  .leaf slice bounds.1

end Direct300.S4778
