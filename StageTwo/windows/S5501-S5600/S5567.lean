import Direct300.Schedule

namespace Direct300.S5567

def slice : Slice := ⟨19523748136, 19527095381, 64809040677, 64820684625, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209203 := by decide +kernel

def plan : Schedule 19523748136 19527095381 64809040677 64820684625 :=
  .leaf slice bounds.1

end Direct300.S5567
