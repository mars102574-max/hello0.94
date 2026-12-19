import Direct300.Schedule

namespace Direct300.S5800

def slice : Slice := ⟨20302957173, 20306298436, 67522080886, 67533724836, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208829 := by decide +kernel

def plan : Schedule 20302957173 20306298436 67522080886 67533724836 :=
  .leaf slice bounds.1

end Direct300.S5800
