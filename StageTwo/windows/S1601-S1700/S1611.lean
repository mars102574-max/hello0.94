import Direct300.Schedule

namespace Direct300.S1611

def slice : Slice := ⟨5985522350, 5989061293, 18742651164, 18754296172, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221184 := by decide +kernel

def plan : Schedule 5985522350 5989061293 18742651164 18754296172 :=
  .leaf slice bounds.1

end Direct300.S1611
