import Direct300.Schedule

namespace Direct300.S2780

def slice : Slice := ⟨10066862976, 10070315130, 32355667186, 32367312194, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215760 := by decide +kernel

def plan : Schedule 10066862976 10070315130 32355667186 32367312194 :=
  .leaf slice bounds.1

end Direct300.S2780
