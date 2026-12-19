import Direct300.Schedule

namespace Direct300.S4170

def slice : Slice := ⟨14819257610, 14822647921, 48542230290, 48553875302, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211895 := by decide +kernel

def plan : Schedule 14819257610 14822647921 48542230290 48553875302 :=
  .leaf slice bounds.1

end Direct300.S4170
