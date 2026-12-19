import Direct300.Schedule

namespace Direct300.S0835

def slice : Slice := ⟨3202965809, 3206610981, 9710805140, 9722437110, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227824 := by decide +kernel

def plan : Schedule 3202965809 3206610981 9710805140 9722437110 :=
  .leaf slice bounds.1

end Direct300.S0835
