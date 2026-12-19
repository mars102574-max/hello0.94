import Direct300.Schedule

namespace Direct300.S4480

def slice : Slice := ⟨15868543770, 15871923061, 52152067671, 52163711619, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211206 := by decide +kernel

def plan : Schedule 15868543770 15871923061 52152067671 52163711619 :=
  .leaf slice bounds.1

end Direct300.S4480
