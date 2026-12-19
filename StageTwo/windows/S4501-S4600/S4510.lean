import Direct300.Schedule

namespace Direct300.S4510

def slice : Slice := ⟨15969908081, 15973286378, 52501386156, 52513030102, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211144 := by decide +kernel

def plan : Schedule 15969908081 15973286378 52501386156 52513030102 :=
  .leaf slice bounds.1

end Direct300.S4510
