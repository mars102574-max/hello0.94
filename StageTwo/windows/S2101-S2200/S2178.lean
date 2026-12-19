import Direct300.Schedule

namespace Direct300.S2178

def slice : Slice := ⟨7977628823, 7981119276, 25345371511, 25357016519, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218154 := by decide +kernel

def plan : Schedule 7977628823 7981119276 25345371511 25357016519 :=
  .leaf slice bounds.1

end Direct300.S2178
