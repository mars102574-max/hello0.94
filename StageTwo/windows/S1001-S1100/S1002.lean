import Direct300.Schedule

namespace Direct300.S1002

def slice : Slice := ⟨3809031878, 3812645831, 11653344065, 11664976036, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225873 := by decide +kernel

def plan : Schedule 3809031878 3812645831 11653344065 11664976036 :=
  .leaf slice bounds.1

end Direct300.S1002
