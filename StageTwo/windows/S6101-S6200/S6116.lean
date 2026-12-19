import Direct300.Schedule

namespace Direct300.S6116

def slice : Slice := ⟨21357570490, 21360904045, 71201568898, 71213212850, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208348 := by decide +kernel

def plan : Schedule 21357570490 21360904045 71201568898 71213212850 :=
  .leaf slice bounds.1

end Direct300.S6116
