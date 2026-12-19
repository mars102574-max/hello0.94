import Direct300.Schedule

namespace Direct300.S4383

def slice : Slice := ⟨15540593300, 15543975854, 51022604579, 51034248530, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211410 := by decide +kernel

def plan : Schedule 15540593300 15543975854 51022604579 51034248530 :=
  .leaf slice bounds.1

end Direct300.S4383
