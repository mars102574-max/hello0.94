import Direct300.Schedule

namespace Direct300.S7115

def slice : Slice := ⟨24676617461, 24679929220, 82833874355, 82845518306, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206985 := by decide +kernel

def plan : Schedule 24676617461 24679929220 82833874355 82845518306 :=
  .leaf slice bounds.1

end Direct300.S7115
