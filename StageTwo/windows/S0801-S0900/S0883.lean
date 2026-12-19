import Direct300.Schedule

namespace Direct300.S0883

def slice : Slice := ⟨3377705489, 3381341034, 10269139682, 10280771649, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 227222 := by decide +kernel

def plan : Schedule 3377705489 3381341034 10269139682 10280771649 :=
  .leaf slice bounds.1

end Direct300.S0883
