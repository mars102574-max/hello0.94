import Direct300.Schedule

namespace Direct300.S0819

def slice : Slice := ⟨3144614733, 3148263249, 9524693624, 9536325596, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 228033 := by decide +kernel

def plan : Schedule 3144614733 3148263249 9524693624 9536325596 :=
  .leaf slice bounds.1

end Direct300.S0819
