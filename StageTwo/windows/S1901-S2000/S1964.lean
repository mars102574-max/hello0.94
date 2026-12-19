import Direct300.Schedule

namespace Direct300.S1964

def slice : Slice := ⟨7228932966, 7232439902, 22853339494, 22864984500, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 219184 := by decide +kernel

def plan : Schedule 7228932966 7232439902 22853339494 22864984500 :=
  .leaf slice bounds.1

end Direct300.S1964
