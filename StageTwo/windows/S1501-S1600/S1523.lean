import Direct300.Schedule

namespace Direct300.S1523

def slice : Slice := ⟨5673690992, 5677239115, 17717890334, 17729535346, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221758 := by decide +kernel

def plan : Schedule 5673690992 5677239115 17717890334 17729535346 :=
  .leaf slice bounds.1

end Direct300.S1523
