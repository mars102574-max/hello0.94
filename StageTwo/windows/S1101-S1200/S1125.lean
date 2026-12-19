import Direct300.Schedule

namespace Direct300.S1125

def slice : Slice := ⟨4252329669, 4255924064, 13084076328, 13095708299, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224650 := by decide +kernel

def plan : Schedule 4252329669 4255924064 13084076328 13095708299 :=
  .leaf slice bounds.1

end Direct300.S1125
