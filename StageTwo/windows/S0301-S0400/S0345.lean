import Direct300.Schedule

namespace Direct300.S0345

def slice : Slice := ⟨1383451043, 1387264603, 4009527116, 4021187383, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 238348 := by decide +kernel

def plan : Schedule 1383451043 1387264603 4009527116 4021187383 :=
  .leaf slice bounds.1

end Direct300.S0345
