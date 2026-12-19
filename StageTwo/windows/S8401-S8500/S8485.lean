import Direct300.Schedule

namespace Direct300.S8485

def slice : Slice := ⟨29196055600, 29199342339, 98786085041, 98797728991, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205422 := by decide +kernel

def plan : Schedule 29196055600 29199342339 98786085041 98797728991 :=
  .leaf slice bounds.1

end Direct300.S8485
