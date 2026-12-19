import Direct300.Schedule

namespace Direct300.S8484

def slice : Slice := ⟨29192768845, 29196055600, 98774441093, 98786085041, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205423 := by decide +kernel

def plan : Schedule 29192768845 29196055600 98774441093 98786085041 :=
  .leaf slice bounds.1

end Direct300.S8484
