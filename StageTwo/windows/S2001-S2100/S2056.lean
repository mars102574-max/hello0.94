import Direct300.Schedule

namespace Direct300.S2056

def slice : Slice := ⟨7551235508, 7554735130, 23924680359, 23936325370, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218727 := by decide +kernel

def plan : Schedule 7551235508 7554735130 23924680359 23936325370 :=
  .leaf slice bounds.1

end Direct300.S2056
