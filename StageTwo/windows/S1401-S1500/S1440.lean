import Direct300.Schedule

namespace Direct300.S1440

def slice : Slice := ⟨5378814163, 5382371490, 16751354550, 16762999563, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 222333 := by decide +kernel

def plan : Schedule 5378814163 5382371490 16751354550 16762999563 :=
  .leaf slice bounds.1

end Direct300.S1440
