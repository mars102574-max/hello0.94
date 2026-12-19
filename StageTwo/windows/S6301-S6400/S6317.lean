import Direct300.Schedule

namespace Direct300.S6317

def slice : Slice := ⟨22027143959, 22030472831, 73542002731, 73553646679, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208055 := by decide +kernel

def plan : Schedule 22027143959 22030472831 73542002731 73553646679 :=
  .leaf slice bounds.1

end Direct300.S6317
