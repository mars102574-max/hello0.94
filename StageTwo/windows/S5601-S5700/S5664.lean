import Direct300.Schedule

namespace Direct300.S5664

def slice : Slice := ⟨19848309438, 19851654161, 65938503767, 65950147720, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209046 := by decide +kernel

def plan : Schedule 19848309438 19851654161 65938503767 65950147720 :=
  .leaf slice bounds.1

end Direct300.S5664
