import Direct300.Schedule

namespace Direct300.S5301

def slice : Slice := ⟨18632432093, 18635786508, 61711750136, 61723394082, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209651 := by decide +kernel

def plan : Schedule 18632432093 18635786508 61711750136 61723394082 :=
  .leaf slice bounds.1

end Direct300.S5301
