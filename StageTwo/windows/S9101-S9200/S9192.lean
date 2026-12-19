import Direct300.Schedule

namespace Direct300.S9192

def slice : Slice := ⟨31515751340, 31519026829, 107018357273, 107030001221, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204719 := by decide +kernel

def plan : Schedule 31515751340 31519026829 107018357273 107030001221 :=
  .leaf slice bounds.1

end Direct300.S9192
