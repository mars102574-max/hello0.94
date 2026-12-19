import Direct300.Schedule

namespace Direct300.S2061

def slice : Slice := ⟨7568732842, 7572232076, 23982905407, 23994550415, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218703 := by decide +kernel

def plan : Schedule 7568732842 7572232076 23982905407 23994550415 :=
  .leaf slice bounds.1

end Direct300.S2061
