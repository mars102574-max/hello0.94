import Direct300.Schedule

namespace Direct300.S8257

def slice : Slice := ⟨28446240958, 28449531543, 96131264575, 96142908526, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205662 := by decide +kernel

def plan : Schedule 28446240958 28449531543 96131264575 96142908526 :=
  .leaf slice bounds.1

end Direct300.S8257
