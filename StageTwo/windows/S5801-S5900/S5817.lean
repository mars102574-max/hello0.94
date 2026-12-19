import Direct300.Schedule

namespace Direct300.S5817

def slice : Slice := ⟨20359755235, 20363096072, 67720028026, 67731671976, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208803 := by decide +kernel

def plan : Schedule 20359755235 20363096072 67720028026 67731671976 :=
  .leaf slice bounds.1

end Direct300.S5817
