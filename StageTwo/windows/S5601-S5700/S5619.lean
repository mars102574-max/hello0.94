import Direct300.Schedule

namespace Direct300.S5619

def slice : Slice := ⟨19697770187, 19701116074, 65414526046, 65426169996, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209118 := by decide +kernel

def plan : Schedule 19697770187 19701116074 65414526046 65426169996 :=
  .leaf slice bounds.1

end Direct300.S5619
