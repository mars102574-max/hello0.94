import Direct300.Schedule

namespace Direct300.S5456

def slice : Slice := ⟨19152039542, 19155389733, 63516562293, 63528206242, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209387 := by decide +kernel

def plan : Schedule 19152039542 19155389733 63516562293 63528206242 :=
  .leaf slice bounds.1

end Direct300.S5456
