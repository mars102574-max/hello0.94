import Direct300.Schedule

namespace Direct300.S5067

def slice : Slice := ⟨17846725090, 17850086145, 58987065972, 58998709924, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210066 := by decide +kernel

def plan : Schedule 17846725090 17850086145 58987065972 58998709924 :=
  .leaf slice bounds.1

end Direct300.S5067
