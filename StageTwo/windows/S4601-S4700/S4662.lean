import Direct300.Schedule

namespace Direct300.S4662

def slice : Slice := ⟨16483035182, 16486408554, 54271266463, 54282910414, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210836 := by decide +kernel

def plan : Schedule 16483035182 16486408554 54271266463 54282910414 :=
  .leaf slice bounds.1

end Direct300.S4662
