import Direct300.Schedule

namespace Direct300.S6201

def slice : Slice := ⟨21640838391, 21644169945, 72191304600, 72202948549, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208223 := by decide +kernel

def plan : Schedule 21640838391 21644169945 72191304600 72202948549 :=
  .leaf slice bounds.1

end Direct300.S6201
