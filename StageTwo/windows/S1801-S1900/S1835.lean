import Direct300.Schedule

namespace Direct300.S1835

def slice : Slice := ⟨6775837613, 6779355461, 21351133275, 21362778286, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219866 := by decide +kernel

def plan : Schedule 6775837613 6779355461 21351133275 21362778286 :=
  .leaf slice bounds.1

end Direct300.S1835
