import Direct300.Schedule

namespace Direct300.S8139

def slice : Slice := ⟨28057831141, 28061123762, 94757278548, 94768922498, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205789 := by decide +kernel

def plan : Schedule 28057831141 28061123762 94757278548 94768922498 :=
  .leaf slice bounds.1

end Direct300.S8139
