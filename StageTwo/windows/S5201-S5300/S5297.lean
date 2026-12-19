import Direct300.Schedule

namespace Direct300.S5297

def slice : Slice := ⟨18619014152, 18622368679, 61665174335, 61676818285, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209658 := by decide +kernel

def plan : Schedule 18619014152 18622368679 61665174335 61676818285 :=
  .leaf slice bounds.1

end Direct300.S5297
