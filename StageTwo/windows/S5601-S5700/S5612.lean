import Direct300.Schedule

namespace Direct300.S5612

def slice : Slice := ⟨19674348251, 19677694320, 65333018400, 65344662350, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209130 := by decide +kernel

def plan : Schedule 19674348251 19677694320 65333018400 65344662350 :=
  .leaf slice bounds.1

end Direct300.S5612
