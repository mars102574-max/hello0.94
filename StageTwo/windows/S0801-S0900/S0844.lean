import Direct300.Schedule

namespace Direct300.S0844

def slice : Slice := ⟨3235764938, 3239408259, 9815492867, 9827124835, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 227708 := by decide +kernel

def plan : Schedule 3235764938 3239408259 9815492867 9827124835 :=
  .leaf slice bounds.1

end Direct300.S0844
