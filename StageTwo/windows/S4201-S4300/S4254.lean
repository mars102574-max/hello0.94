import Direct300.Schedule

namespace Direct300.S4254

def slice : Slice := ⟨15103919325, 15107306649, 49520411083, 49532056092, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211708 := by decide +kernel

def plan : Schedule 15103919325 15107306649 49520411083 49532056092 :=
  .leaf slice bounds.1

end Direct300.S4254
