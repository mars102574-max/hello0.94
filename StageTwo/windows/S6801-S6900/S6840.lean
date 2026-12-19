import Direct300.Schedule

namespace Direct300.S6840

def slice : Slice := ⟨23765109476, 23768426886, 79631788271, 79643432220, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207339 := by decide +kernel

def plan : Schedule 23765109476 23768426886 79631788271 79643432220 :=
  .leaf slice bounds.1

end Direct300.S6840
