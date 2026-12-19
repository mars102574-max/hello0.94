import Direct300.Schedule

namespace Direct300.S2910

def slice : Slice := ⟨10515182500, 10518627574, 33869518411, 33881163422, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215318 := by decide +kernel

def plan : Schedule 10515182500 10518627574 33869518411 33881163422 :=
  .leaf slice bounds.1

end Direct300.S2910
