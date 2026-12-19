import Direct300.Schedule

namespace Direct300.S6699

def slice : Slice := ⟨23297142861, 23300463266, 77989991402, 78001635355, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207526 := by decide +kernel

def plan : Schedule 23297142861 23300463266 77989991402 78001635355 :=
  .leaf slice bounds.1

end Direct300.S6699
