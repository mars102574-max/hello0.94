import Direct300.Schedule

namespace Direct300.S7079

def slice : Slice := ⟨24557380729, 24560693214, 82414692176, 82426336127, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207031 := by decide +kernel

def plan : Schedule 24557380729 24560693214 82414692176 82426336127 :=
  .leaf slice bounds.1

end Direct300.S7079
