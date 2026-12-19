import Direct300.Schedule

namespace Direct300.S7379

def slice : Slice := ⟨25550232486, 25553539038, 85907876998, 85919520949, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206660 := by decide +kernel

def plan : Schedule 25550232486 25553539038 85907876998 85919520949 :=
  .leaf slice bounds.1

end Direct300.S7379
