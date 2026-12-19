import Direct300.Schedule

namespace Direct300.S5864

def slice : Slice := ⟨20516747591, 20520087257, 68267293648, 68278937599, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208730 := by decide +kernel

def plan : Schedule 20516747591 20520087257 68267293648 68278937599 :=
  .leaf slice bounds.1

end Direct300.S5864
