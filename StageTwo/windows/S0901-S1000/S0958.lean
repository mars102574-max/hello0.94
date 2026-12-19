import Direct300.Schedule

namespace Direct300.S0958

def slice : Slice := ⟨3649847420, 3653469014, 11141537402, 11153169373, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226350 := by decide +kernel

def plan : Schedule 3649847420 3653469014 11141537402 11153169373 :=
  .leaf slice bounds.1

end Direct300.S0958
