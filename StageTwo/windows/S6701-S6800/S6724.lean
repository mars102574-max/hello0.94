import Direct300.Schedule

namespace Direct300.S6724

def slice : Slice := ⟨23380146532, 23383466401, 78281090137, 78292734088, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207492 := by decide +kernel

def plan : Schedule 23380146532 23383466401 78281090137 78292734088 :=
  .leaf slice bounds.1

end Direct300.S6724
