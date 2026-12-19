import Direct300.Schedule

namespace Direct300.S5879

def slice : Slice := ⟨20566839973, 20570179266, 68441952893, 68453596839, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208706 := by decide +kernel

def plan : Schedule 20566839973 20570179266 68441952893 68453596839 :=
  .leaf slice bounds.1

end Direct300.S5879
