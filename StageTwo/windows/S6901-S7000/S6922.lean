import Direct300.Schedule

namespace Direct300.S6922

def slice : Slice := ⟨24037067676, 24040383375, 80586592122, 80598236070, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207232 := by decide +kernel

def plan : Schedule 24037067676 24040383375 80586592122 80598236070 :=
  .leaf slice bounds.1

end Direct300.S6922
