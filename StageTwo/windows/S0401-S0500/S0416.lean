import Direct300.Schedule

namespace Direct300.S0416

def slice : Slice := ⟨1652819342, 1656588788, 4837009868, 4848641840, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 235591 := by decide +kernel

def plan : Schedule 1652819342 1656588788 4837009868 4848641840 :=
  .leaf slice bounds.1

end Direct300.S0416
