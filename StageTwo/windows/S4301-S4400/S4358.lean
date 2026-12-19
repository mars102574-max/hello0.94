import Direct300.Schedule

namespace Direct300.S4358

def slice : Slice := ⟨15456014373, 15459398088, 50731492066, 50743137074, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211483 := by decide +kernel

def plan : Schedule 15456014373 15459398088 50731492066 50743137074 :=
  .leaf slice bounds.1

end Direct300.S4358
