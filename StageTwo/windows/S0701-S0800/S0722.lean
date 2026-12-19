import Direct300.Schedule

namespace Direct300.S0722

def slice : Slice := ⟨2789658472, 2793328920, 8396392572, 8408024543, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229403 := by decide +kernel

def plan : Schedule 2789658472 2793328920 8396392572 8408024543 :=
  .leaf slice bounds.1

end Direct300.S0722
