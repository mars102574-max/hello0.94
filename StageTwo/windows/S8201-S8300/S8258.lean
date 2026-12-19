import Direct300.Schedule

namespace Direct300.S8258

def slice : Slice := ⟨28449531543, 28452822111, 96142908526, 96154552477, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205661 := by decide +kernel

def plan : Schedule 28449531543 28452822111 96142908526 96154552477 :=
  .leaf slice bounds.1

end Direct300.S8258
