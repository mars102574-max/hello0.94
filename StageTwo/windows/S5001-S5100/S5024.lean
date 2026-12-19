import Direct300.Schedule

namespace Direct300.S5024

def slice : Slice := ⟨17702172154, 17705534464, 58486376151, 58498020097, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210145 := by decide +kernel

def plan : Schedule 17702172154 17705534464 58486376151 58498020097 :=
  .leaf slice bounds.1

end Direct300.S5024
