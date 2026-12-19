import Direct300.Schedule

namespace Direct300.S8794

def slice : Slice := ⟨30210877136, 30214158838, 102384065406, 102395709356, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205107 := by decide +kernel

def plan : Schedule 30210877136 30214158838 102384065406 102395709356 :=
  .leaf slice bounds.1

end Direct300.S8794
