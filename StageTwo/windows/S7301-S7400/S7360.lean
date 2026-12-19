import Direct300.Schedule

namespace Direct300.S7360

def slice : Slice := ⟨25487404327, 25490711247, 85686641959, 85698285910, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206683 := by decide +kernel

def plan : Schedule 25487404327 25490711247 85686641959 85698285910 :=
  .leaf slice bounds.1

end Direct300.S7360
