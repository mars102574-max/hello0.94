import Direct300.Schedule

namespace Direct300.S0556

def slice : Slice := ⟨2176682685, 2180399408, 6465485617, 6477117585, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 232296 := by decide +kernel

def plan : Schedule 2176682685 2180399408 6465485617 6477117585 :=
  .leaf slice bounds.1

end Direct300.S0556
