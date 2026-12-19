import Direct300.Schedule

namespace Direct300.S5209

def slice : Slice := ⟨18323706643, 18327063630, 60640506790, 60652150738, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209812 := by decide +kernel

def plan : Schedule 18323706643 18327063630 60640506790 60652150738 :=
  .leaf slice bounds.1

end Direct300.S5209
