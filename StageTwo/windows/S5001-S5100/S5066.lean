import Direct300.Schedule

namespace Direct300.S5066

def slice : Slice := ⟨17843364007, 17846725090, 58975422025, 58987065972, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210068 := by decide +kernel

def plan : Schedule 17843364007 17846725090 58975422025 58987065972 :=
  .leaf slice bounds.1

end Direct300.S5066
