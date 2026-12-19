import Direct300.Schedule

namespace Direct300.S8771

def slice : Slice := ⟨30135393581, 30138675651, 102116254571, 102127898520, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205130 := by decide +kernel

def plan : Schedule 30135393581 30138675651 102116254571 102127898520 :=
  .leaf slice bounds.1

end Direct300.S8771
