import Direct300.Schedule

namespace Direct300.S9157

def slice : Slice := ⟨31401099602, 31404375626, 106610819040, 106622462992, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204752 := by decide +kernel

def plan : Schedule 31401099602 31404375626 106610819040 106622462992 :=
  .leaf slice bounds.1

end Direct300.S9157
