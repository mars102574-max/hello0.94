import Direct300.Schedule

namespace Direct300.S5065

def slice : Slice := ⟨17840002894, 17843364007, 58963778075, 58975422025, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210070 := by decide +kernel

def plan : Schedule 17840002894 17843364007 58963778075 58975422025 :=
  .leaf slice bounds.1

end Direct300.S5065
