import Direct300.Schedule

namespace Direct300.S8265

def slice : Slice := ⟨28472565157, 28475855605, 96224416174, 96236060124, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205653 := by decide +kernel

def plan : Schedule 28472565157 28475855605 96224416174 96236060124 :=
  .leaf slice bounds.1

end Direct300.S8265
