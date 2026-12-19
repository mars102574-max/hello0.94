import Direct300.Schedule

namespace Direct300.S0988

def slice : Slice := ⟨3758418655, 3762034999, 11490496489, 11502128462, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 226022 := by decide +kernel

def plan : Schedule 3758418655 3762034999 11490496489 11502128462 :=
  .leaf slice bounds.1

end Direct300.S0988
