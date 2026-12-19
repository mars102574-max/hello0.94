import Direct300.Schedule

namespace Direct300.S1113

def slice : Slice := ⟨4209185240, 4212781437, 12944492695, 12956124664, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224763 := by decide +kernel

def plan : Schedule 4209185240 4212781437 12944492695 12956124664 :=
  .leaf slice bounds.1

end Direct300.S1113
