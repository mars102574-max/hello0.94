import Direct300.Schedule

namespace Direct300.S0765

def slice : Slice := ⟨2947273395, 2950933745, 8896567268, 8908199235, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 228772 := by decide +kernel

def plan : Schedule 2947273395 2950933745 8896567268 8908199235 :=
  .leaf slice bounds.1

end Direct300.S0765
