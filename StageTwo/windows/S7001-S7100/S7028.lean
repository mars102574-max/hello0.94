import Direct300.Schedule

namespace Direct300.S7028

def slice : Slice := ⟨24388417110, 24391730631, 81820850757, 81832494708, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207096 := by decide +kernel

def plan : Schedule 24388417110 24391730631 81820850757 81832494708 :=
  .leaf slice bounds.1

end Direct300.S7028
