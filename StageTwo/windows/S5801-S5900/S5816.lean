import Direct300.Schedule

namespace Direct300.S5816

def slice : Slice := ⟨20356414373, 20359755235, 67708384078, 67720028026, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208804 := by decide +kernel

def plan : Schedule 20356414373 20359755235 67708384078 67720028026 :=
  .leaf slice bounds.1

end Direct300.S5816
