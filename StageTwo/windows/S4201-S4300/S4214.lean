import Direct300.Schedule

namespace Direct300.S4214

def slice : Slice := ⟨14968397407, 14971786146, 49054610705, 49066255717, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211797 := by decide +kernel

def plan : Schedule 14968397407 14971786146 49054610705 49066255717 :=
  .leaf slice bounds.1

end Direct300.S4214
