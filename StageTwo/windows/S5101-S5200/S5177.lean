import Direct300.Schedule

namespace Direct300.S5177

def slice : Slice := ⟨18216268119, 18219626012, 60267900407, 60279544356, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209869 := by decide +kernel

def plan : Schedule 18216268119 18219626012 60267900407 60279544356 :=
  .leaf slice bounds.1

end Direct300.S5177
