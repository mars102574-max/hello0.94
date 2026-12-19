import Direct300.Schedule

namespace Direct300.S4932

def slice : Slice := ⟨17392713186, 17396078224, 57415132804, 57426776754, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210315 := by decide +kernel

def plan : Schedule 17392713186 17396078224 57415132804 57426776754 :=
  .leaf slice bounds.1

end Direct300.S4932
