import Direct300.Schedule

namespace Direct300.S0114

def slice : Slice := ⟨482309885, 486340073, 1316945824, 1328594339, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 251887 := by decide +kernel

def plan : Schedule 482309885 486340073 1316945824 1328594339 :=
  .leaf slice bounds.1

end Direct300.S0114
