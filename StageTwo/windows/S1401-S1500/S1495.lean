import Direct300.Schedule

namespace Direct300.S1495

def slice : Slice := ⟨5574299594, 5577850758, 17391830072, 17403475078, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 221948 := by decide +kernel

def plan : Schedule 5574299594 5577850758 17391830072 17403475078 :=
  .leaf slice bounds.1

end Direct300.S1495
