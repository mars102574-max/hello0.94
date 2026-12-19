import Direct300.Schedule

namespace Direct300.S8763

def slice : Slice := ⟨30109136445, 30112418643, 102023102978, 102034746927, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205138 := by decide +kernel

def plan : Schedule 30109136445 30112418643 102023102978 102034746927 :=
  .leaf slice bounds.1

end Direct300.S8763
