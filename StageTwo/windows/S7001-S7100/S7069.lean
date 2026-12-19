import Direct300.Schedule

namespace Direct300.S7069

def slice : Slice := ⟨24524254768, 24527567455, 82298252683, 82309896632, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207043 := by decide +kernel

def plan : Schedule 24524254768 24527567455 82298252683 82309896632 :=
  .leaf slice bounds.1

end Direct300.S7069
