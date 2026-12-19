import Direct300.Schedule

namespace Direct300.S3746

def slice : Slice := ⟨13378402007, 13381808461, 43604746293, 43616391304, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212904 := by decide +kernel

def plan : Schedule 13378402007 13381808461 43604746293 43616391304 :=
  .leaf slice bounds.1

end Direct300.S3746
