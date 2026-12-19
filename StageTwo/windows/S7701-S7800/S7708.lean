import Direct300.Schedule

namespace Direct300.S7708

def slice : Slice := ⟨26637060957, 26640361296, 89738736353, 89750380304, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206272 := by decide +kernel

def plan : Schedule 26637060957 26640361296 89738736353 89750380304 :=
  .leaf slice bounds.1

end Direct300.S7708
