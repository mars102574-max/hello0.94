import Direct300.Schedule

namespace Direct300.S4614

def slice : Slice := ⟨16321075758, 16324450666, 53712356893, 53724000841, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210932 := by decide +kernel

def plan : Schedule 16321075758 16324450666 53712356893 53724000841 :=
  .leaf slice bounds.1

end Direct300.S4614
