import Direct300.Schedule

namespace Direct300.S6117

def slice : Slice := ⟨21360904045, 21364237575, 71213212850, 71224856798, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208346 := by decide +kernel

def plan : Schedule 21360904045 21364237575 71213212850 71224856798 :=
  .leaf slice bounds.1

end Direct300.S6117
