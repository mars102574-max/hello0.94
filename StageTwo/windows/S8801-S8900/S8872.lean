import Direct300.Schedule

namespace Direct300.S8872

def slice : Slice := ⟨30466802001, 30470082461, 103292293462, 103303937410, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205029 := by decide +kernel

def plan : Schedule 30466802001 30470082461 103292293462 103303937410 :=
  .leaf slice bounds.1

end Direct300.S8872
