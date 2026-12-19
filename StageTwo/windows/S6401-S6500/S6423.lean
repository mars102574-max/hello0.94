import Direct300.Schedule

namespace Direct300.S6423

def slice : Slice := ⟨22379877822, 22383204290, 74776261368, 74787905318, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207905 := by decide +kernel

def plan : Schedule 22379877822 22383204290 74776261368 74787905318 :=
  .leaf slice bounds.1

end Direct300.S6423
