import Direct300.Schedule

namespace Direct300.S0346

def slice : Slice := ⟨1387264603, 1391077617, 4021187383, 4032847651, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 238314 := by decide +kernel

def plan : Schedule 1387264603 1391077617 4021187383 4032847651 :=
  .leaf slice bounds.1

end Direct300.S0346
