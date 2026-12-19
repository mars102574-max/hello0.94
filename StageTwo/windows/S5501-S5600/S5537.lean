import Direct300.Schedule

namespace Direct300.S5537

def slice : Slice := ⟨19423318550, 19426666585, 64459722194, 64471366143, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209253 := by decide +kernel

def plan : Schedule 19423318550 19426666585 64459722194 64471366143 :=
  .leaf slice bounds.1

end Direct300.S5537
