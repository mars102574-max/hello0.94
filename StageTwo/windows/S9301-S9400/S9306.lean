import Direct300.Schedule

namespace Direct300.S9306

def slice : Slice := ⟨31889059381, 31892333144, 108345767504, 108357411453, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204611 := by decide +kernel

def plan : Schedule 31889059381 31892333144 108345767504 108357411453 :=
  .leaf slice bounds.1

end Direct300.S9306
