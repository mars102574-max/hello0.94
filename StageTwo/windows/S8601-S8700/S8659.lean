import Direct300.Schedule

namespace Direct300.S8659

def slice : Slice := ⟨29767699809, 29770983687, 100812132239, 100823776187, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205243 := by decide +kernel

def plan : Schedule 29767699809 29770983687 100812132239 100823776187 :=
  .leaf slice bounds.1

end Direct300.S8659
