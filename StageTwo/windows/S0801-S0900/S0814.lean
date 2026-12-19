import Direct300.Schedule

namespace Direct300.S0814

def slice : Slice := ⟨3126368981, 3130018555, 9466533779, 9478165745, 11631966⟩

theorem bounds : slice.Valid ∧ slice.pages = 228099 := by decide +kernel

def plan : Schedule 3126368981 3130018555 9466533779 9478165745 :=
  .leaf slice bounds.1

end Direct300.S0814
