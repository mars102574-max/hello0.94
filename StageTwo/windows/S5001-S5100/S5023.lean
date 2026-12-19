import Direct300.Schedule

namespace Direct300.S5023

def slice : Slice := ⟨17698809814, 17702172154, 58474732201, 58486376151, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210147 := by decide +kernel

def plan : Schedule 17698809814 17702172154 58474732201 58486376151 :=
  .leaf slice bounds.1

end Direct300.S5023
