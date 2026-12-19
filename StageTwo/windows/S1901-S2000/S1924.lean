import Direct300.Schedule

namespace Direct300.S1924

def slice : Slice := ⟨7088588147, 7092098382, 22387539114, 22399184126, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219390 := by decide +kernel

def plan : Schedule 7088588147 7092098382 22387539114 22399184126 :=
  .leaf slice bounds.1

end Direct300.S1924
