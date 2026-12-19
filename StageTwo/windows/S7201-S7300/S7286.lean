import Direct300.Schedule

namespace Direct300.S7286

def slice : Slice := ⟨25242638266, 25245946628, 84824989705, 84836633653, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206773 := by decide +kernel

def plan : Schedule 25242638266 25245946628 84824989705 84836633653 :=
  .leaf slice bounds.1

end Direct300.S7286
