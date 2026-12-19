import Direct300.Schedule

namespace Direct300.S5697

def slice : Slice := ⟨19958671700, 19962015575, 66322754099, 66334398048, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208993 := by decide +kernel

def plan : Schedule 19958671700 19962015575 66322754099 66334398048 :=
  .leaf slice bounds.1

end Direct300.S5697
