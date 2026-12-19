import Direct300.Schedule

namespace Direct300.S0721

def slice : Slice := ⟨2785987783, 2789658472, 8384760604, 8396392572, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229419 := by decide +kernel

def plan : Schedule 2785987783 2789658472 8384760604 8396392572 :=
  .leaf slice bounds.1

end Direct300.S0721
