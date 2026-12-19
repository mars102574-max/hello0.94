import Direct300.Schedule

namespace Direct300.S5214

def slice : Slice := ⟨18340491297, 18343848143, 60698726537, 60710370486, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209803 := by decide +kernel

def plan : Schedule 18340491297 18343848143 60698726537 60710370486 :=
  .leaf slice bounds.1

end Direct300.S5214
