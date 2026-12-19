import Direct300.Schedule

namespace Direct300.S4613

def slice : Slice := ⟨16317700817, 16321075758, 53700712942, 53712356893, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210934 := by decide +kernel

def plan : Schedule 16317700817 16321075758 53700712942 53712356893 :=
  .leaf slice bounds.1

end Direct300.S4613
