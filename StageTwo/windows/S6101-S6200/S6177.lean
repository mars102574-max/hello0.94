import Direct300.Schedule

namespace Direct300.S6177

def slice : Slice := ⟨21560874072, 21564206188, 71911849814, 71923493764, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208258 := by decide +kernel

def plan : Schedule 21560874072 21564206188 71911849814 71923493764 :=
  .leaf slice bounds.1

end Direct300.S6177
