import Direct300.Schedule

namespace Direct300.S4460

def slice : Slice := ⟨15800950957, 15804330914, 51919188685, 51930832632, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211248 := by decide +kernel

def plan : Schedule 15800950957 15804330914 51919188685 51930832632 :=
  .leaf slice bounds.1

end Direct300.S4460
