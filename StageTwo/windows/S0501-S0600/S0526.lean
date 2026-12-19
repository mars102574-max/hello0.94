import Direct300.Schedule

namespace Direct300.S0526

def slice : Slice := ⟨2065027938, 2068754632, 6116526528, 6128158498, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232919 := by decide +kernel

def plan : Schedule 2065027938 2068754632 6116526528 6128158498 :=
  .leaf slice bounds.1

end Direct300.S0526
