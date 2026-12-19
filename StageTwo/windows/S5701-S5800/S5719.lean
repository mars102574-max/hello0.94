import Direct300.Schedule

namespace Direct300.S5719

def slice : Slice := ⟨20032231039, 20035574351, 66578920987, 66590564934, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208957 := by decide +kernel

def plan : Schedule 20032231039 20035574351 66578920987 66590564934 :=
  .leaf slice bounds.1

end Direct300.S5719
