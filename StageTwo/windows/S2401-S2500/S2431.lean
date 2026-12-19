import Direct300.Schedule

namespace Direct300.S2431

def slice : Slice := ⟨8858483794, 8861956899, 28291558894, 28303203906, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217070 := by decide +kernel

def plan : Schedule 8858483794 8861956899 28291558894 28303203906 :=
  .leaf slice bounds.1

end Direct300.S2431
