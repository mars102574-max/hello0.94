import Direct300.Schedule

namespace Direct300.S4394

def slice : Slice := ⟨15577799519, 15581181698, 51150688023, 51162331971, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211387 := by decide +kernel

def plan : Schedule 15577799519 15581181698 51150688023 51162331971 :=
  .leaf slice bounds.1

end Direct300.S4394
