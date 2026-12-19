import Direct300.Schedule

namespace Direct300.S5243

def slice : Slice := ⟨18437828415, 18441184446, 61036401070, 61048045018, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209752 := by decide +kernel

def plan : Schedule 18437828415 18441184446 61036401070 61048045018 :=
  .leaf slice bounds.1

end Direct300.S5243
