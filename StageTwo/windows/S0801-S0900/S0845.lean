import Direct300.Schedule

namespace Direct300.S0845

def slice : Slice := ⟨3239408259, 3243051377, 9827124835, 9838756806, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227695 := by decide +kernel

def plan : Schedule 3239408259 3243051377 9827124835 9838756806 :=
  .leaf slice bounds.1

end Direct300.S0845
