import Direct300.Schedule

namespace Direct300.S8707

def slice : Slice := ⟨29925307665, 29928590765, 101371041809, 101382685759, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205194 := by decide +kernel

def plan : Schedule 29925307665 29928590765 101371041809 101382685759 :=
  .leaf slice bounds.1

end Direct300.S8707
