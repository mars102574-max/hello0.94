import Direct300.Schedule

namespace Direct300.S4810

def slice : Slice := ⟨16981951882, 16985320622, 55994570977, 56006214925, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210547 := by decide +kernel

def plan : Schedule 16981951882 16985320622 55994570977 56006214925 :=
  .leaf slice bounds.1

end Direct300.S4810
