import Direct300.Schedule

namespace Direct300.S4464

def slice : Slice := ⟨15814470586, 15817850410, 51965764480, 51977408430, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211239 := by decide +kernel

def plan : Schedule 15814470586 15817850410 51965764480 51977408430 :=
  .leaf slice bounds.1

end Direct300.S4464
