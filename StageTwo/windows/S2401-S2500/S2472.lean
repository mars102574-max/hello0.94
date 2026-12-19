import Direct300.Schedule

namespace Direct300.S2472

def slice : Slice := ⟨9000828400, 9004298879, 28769004283, 28780649293, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216905 := by decide +kernel

def plan : Schedule 9000828400 9004298879 28769004283 28780649293 :=
  .leaf slice bounds.1

end Direct300.S2472
