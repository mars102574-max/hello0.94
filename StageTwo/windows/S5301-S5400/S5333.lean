import Direct300.Schedule

namespace Direct300.S5333

def slice : Slice := ⟨18739759696, 18743113228, 62084356517, 62096000463, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209596 := by decide +kernel

def plan : Schedule 18739759696 18743113228 62084356517 62096000463 :=
  .leaf slice bounds.1

end Direct300.S5333
