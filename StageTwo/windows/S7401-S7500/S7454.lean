import Direct300.Schedule

namespace Direct300.S7454

def slice : Slice := ⟨25798170390, 25801475499, 86781173206, 86792817155, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206570 := by decide +kernel

def plan : Schedule 25798170390 25801475499 86781173206 86792817155 :=
  .leaf slice bounds.1

end Direct300.S7454
