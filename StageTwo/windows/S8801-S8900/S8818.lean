import Direct300.Schedule

namespace Direct300.S8818

def slice : Slice := ⟨30289633567, 30292914886, 102663520194, 102675164145, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205083 := by decide +kernel

def plan : Schedule 30289633567 30292914886 102663520194 102675164145 :=
  .leaf slice bounds.1

end Direct300.S8818
