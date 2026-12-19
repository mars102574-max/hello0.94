import Direct300.Schedule

namespace Direct300.S6977

def slice : Slice := ⟨24219400457, 24222715021, 81227009339, 81238653286, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207161 := by decide +kernel

def plan : Schedule 24219400457 24222715021 81227009339 81238653286 :=
  .leaf slice bounds.1

end Direct300.S6977
