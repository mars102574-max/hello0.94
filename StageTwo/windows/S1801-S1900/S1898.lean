import Direct300.Schedule

namespace Direct300.S1898

def slice : Slice := ⟨6997292647, 7000805065, 22084768871, 22096413881, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219527 := by decide +kernel

def plan : Schedule 6997292647 7000805065 22084768871 22096413881 :=
  .leaf slice bounds.1

end Direct300.S1898
