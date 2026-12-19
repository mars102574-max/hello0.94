import Direct300.Schedule

namespace Direct300.S5208

def slice : Slice := ⟨18320349627, 18323706643, 60628862839, 60640506790, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209814 := by decide +kernel

def plan : Schedule 18320349627 18323706643 60628862839 60640506790 :=
  .leaf slice bounds.1

end Direct300.S5208
