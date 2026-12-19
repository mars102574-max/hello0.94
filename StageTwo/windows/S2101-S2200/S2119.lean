import Direct300.Schedule

namespace Direct300.S2119

def slice : Slice := ⟨7771561853, 7775056668, 24658315956, 24669960962, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 218426 := by decide +kernel

def plan : Schedule 7771561853 7775056668 24658315956 24669960962 :=
  .leaf slice bounds.1

end Direct300.S2119
