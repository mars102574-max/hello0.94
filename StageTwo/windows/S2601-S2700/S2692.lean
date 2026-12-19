import Direct300.Schedule

namespace Direct300.S2692

def slice : Slice := ⟨9762852142, 9766309297, 31330906356, 31342551364, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216073 := by decide +kernel

def plan : Schedule 9762852142 9766309297 31330906356 31342551364 :=
  .leaf slice bounds.1

end Direct300.S2692
