import Direct300.Schedule

namespace Direct300.S8291

def slice : Slice := ⟨28558111248, 28561401252, 96527158857, 96538802806, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205626 := by decide +kernel

def plan : Schedule 28558111248 28561401252 96527158857 96538802806 :=
  .leaf slice bounds.1

end Direct300.S8291
