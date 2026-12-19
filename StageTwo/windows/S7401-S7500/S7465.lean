import Direct300.Schedule

namespace Direct300.S7465

def slice : Slice := ⟨25834525539, 25837830438, 86909256647, 86920900597, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206557 := by decide +kernel

def plan : Schedule 25834525539 25837830438 86909256647 86920900597 :=
  .leaf slice bounds.1

end Direct300.S7465
