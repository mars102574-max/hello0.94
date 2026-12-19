import Direct300.Schedule

namespace Direct300.S7630

def slice : Slice := ⟨26379577518, 26382879303, 88830508302, 88842152250, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206362 := by decide +kernel

def plan : Schedule 26379577518 26382879303 88830508302 88842152250 :=
  .leaf slice bounds.1

end Direct300.S7630
