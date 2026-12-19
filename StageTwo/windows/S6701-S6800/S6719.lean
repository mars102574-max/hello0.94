import Direct300.Schedule

namespace Direct300.S6719

def slice : Slice := ⟨23363546870, 23366866845, 78222870394, 78234514342, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207499 := by decide +kernel

def plan : Schedule 23363546870 23366866845 78222870394 78234514342 :=
  .leaf slice bounds.1

end Direct300.S6719
