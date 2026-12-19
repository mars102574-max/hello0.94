import Direct300.Schedule

namespace Direct300.S1126

def slice : Slice := ⟨4255924064, 4259518309, 13095708299, 13107340269, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224641 := by decide +kernel

def plan : Schedule 4255924064 4259518309 13095708299 13107340269 :=
  .leaf slice bounds.1

end Direct300.S1126
