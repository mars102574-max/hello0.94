import Direct300.Schedule

namespace Direct300.S7391

def slice : Slice := ⟨25589909830, 25593216150, 86047604391, 86059248342, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206645 := by decide +kernel

def plan : Schedule 25589909830 25593216150 86047604391 86059248342 :=
  .leaf slice bounds.1

end Direct300.S7391
