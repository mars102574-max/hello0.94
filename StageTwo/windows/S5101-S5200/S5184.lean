import Direct300.Schedule

namespace Direct300.S5184

def slice : Slice := ⟨18239772775, 18243130470, 60349408053, 60361052004, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209856 := by decide +kernel

def plan : Schedule 18239772775 18243130470 60349408053 60361052004 :=
  .leaf slice bounds.1

end Direct300.S5184
