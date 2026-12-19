import Direct300.Schedule

namespace Direct300.S5435

def slice : Slice := ⟨19081679319, 19085030075, 63272039355, 63283683304, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209423 := by decide +kernel

def plan : Schedule 19081679319 19085030075 63272039355 63283683304 :=
  .leaf slice bounds.1

end Direct300.S5435
