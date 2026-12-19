import Direct300.Schedule

namespace Direct300.S6804

def slice : Slice := ⟨23645668700, 23648986868, 79212606090, 79224250040, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207386 := by decide +kernel

def plan : Schedule 23645668700 23648986868 79212606090 79224250040 :=
  .leaf slice bounds.1

end Direct300.S6804
