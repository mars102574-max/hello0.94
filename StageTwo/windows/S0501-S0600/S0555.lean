import Direct300.Schedule

namespace Direct300.S0555

def slice : Slice := ⟨2172965638, 2176682685, 6453853647, 6465485617, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232316 := by decide +kernel

def plan : Schedule 2172965638 2176682685 6453853647 6465485617 :=
  .leaf slice bounds.1

end Direct300.S0555
