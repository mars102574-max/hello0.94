import Direct300.Schedule

namespace Direct300.S0122

def slice : Slice := ⟨514500892, 518516853, 1410133932, 1421782447, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 250998 := by decide +kernel

def plan : Schedule 514500892 518516853 1410133932 1421782447 :=
  .leaf slice bounds.1

end Direct300.S0122
