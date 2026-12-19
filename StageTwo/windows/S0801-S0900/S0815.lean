import Direct300.Schedule

namespace Direct300.S0815

def slice : Slice := ⟨3130018555, 3133667918, 9478165745, 9489797717, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 228086 := by decide +kernel

def plan : Schedule 3130018555 3133667918 9478165745 9489797717 :=
  .leaf slice bounds.1

end Direct300.S0815
