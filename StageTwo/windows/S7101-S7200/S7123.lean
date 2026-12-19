import Direct300.Schedule

namespace Direct300.S7123

def slice : Slice := ⟨24703110967, 24706422564, 82927025953, 82938669899, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206975 := by decide +kernel

def plan : Schedule 24703110967 24706422564 82927025953 82938669899 :=
  .leaf slice bounds.1

end Direct300.S7123
