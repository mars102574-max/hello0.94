import Direct300.Schedule

namespace Direct300.S5940

def slice : Slice := ⟨20770491788, 20773829581, 69152233805, 69163877755, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208613 := by decide +kernel

def plan : Schedule 20770491788 20773829581 69152233805 69163877755 :=
  .leaf slice bounds.1

end Direct300.S5940
