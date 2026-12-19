import Direct300.Schedule

namespace Direct300.S2499

def slice : Slice := ⟨9094509141, 9097977917, 29083419536, 29095064546, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216799 := by decide +kernel

def plan : Schedule 9094509141 9097977917 29083419536 29095064546 :=
  .leaf slice bounds.1

end Direct300.S2499
