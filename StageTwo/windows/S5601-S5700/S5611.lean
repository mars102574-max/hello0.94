import Direct300.Schedule

namespace Direct300.S5611

def slice : Slice := ⟨19671002156, 19674348251, 65321374450, 65333018400, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209131 := by decide +kernel

def plan : Schedule 19671002156 19674348251 65321374450 65333018400 :=
  .leaf slice bounds.1

end Direct300.S5611
