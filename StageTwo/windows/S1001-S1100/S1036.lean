import Direct300.Schedule

namespace Direct300.S1036

def slice : Slice := ⟨3931812325, 3935420620, 12048831033, 12060463004, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225519 := by decide +kernel

def plan : Schedule 3931812325 3935420620 12048831033 12060463004 :=
  .leaf slice bounds.1

end Direct300.S1036
