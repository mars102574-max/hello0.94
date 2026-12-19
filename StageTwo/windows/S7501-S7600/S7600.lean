import Direct300.Schedule

namespace Direct300.S7600

def slice : Slice := ⟨26280515279, 26283817625, 88481189817, 88492833767, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206397 := by decide +kernel

def plan : Schedule 26280515279 26283817625 88481189817 88492833767 :=
  .leaf slice bounds.1

end Direct300.S7600
