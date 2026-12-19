import Direct300.Schedule

namespace Direct300.S5536

def slice : Slice := ⟨19419970488, 19423318550, 64448078243, 64459722194, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209254 := by decide +kernel

def plan : Schedule 19419970488 19423318550 64448078243 64459722194 :=
  .leaf slice bounds.1

end Direct300.S5536
