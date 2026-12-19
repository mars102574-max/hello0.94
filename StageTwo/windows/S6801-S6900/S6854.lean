import Direct300.Schedule

namespace Direct300.S6854

def slice : Slice := ⟨23811551308, 23814868425, 79794803561, 79806447512, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207320 := by decide +kernel

def plan : Schedule 23811551308 23814868425 79794803561 79806447512 :=
  .leaf slice bounds.1

end Direct300.S6854
