import Direct300.Schedule

namespace Direct300.S0115

def slice : Slice := ⟨486340073, 490368423, 1328594339, 1340242851, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 251772 := by decide +kernel

def plan : Schedule 486340073 490368423 1328594339 1340242851 :=
  .leaf slice bounds.1

end Direct300.S0115
