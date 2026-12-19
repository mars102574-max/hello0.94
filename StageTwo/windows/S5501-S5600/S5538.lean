import Direct300.Schedule

namespace Direct300.S5538

def slice : Slice := ⟨19426666585, 19430014594, 64471366143, 64483010094, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209251 := by decide +kernel

def plan : Schedule 19426666585 19430014594 64471366143 64483010094 :=
  .leaf slice bounds.1

end Direct300.S5538
