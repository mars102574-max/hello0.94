import Direct300.Schedule

namespace Direct300.S5225

def slice : Slice := ⟨18377415056, 18380771592, 60826809980, 60838453929, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209784 := by decide +kernel

def plan : Schedule 18377415056 18380771592 60826809980 60838453929 :=
  .leaf slice bounds.1

end Direct300.S5225
