import Direct300.Schedule

namespace Direct300.S4459

def slice : Slice := ⟨15797570966, 15800950957, 51907544735, 51919188685, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211250 := by decide +kernel

def plan : Schedule 15797570966 15800950957 51907544735 51919188685 :=
  .leaf slice bounds.1

end Direct300.S4459
