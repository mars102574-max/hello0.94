import Direct300.Schedule

namespace Direct300.S1346

def slice : Slice := ⟨5043902323, 5047470799, 15656723666, 15668368676, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223030 := by decide +kernel

def plan : Schedule 5043902323 5047470799 15656723666 15668368676 :=
  .leaf slice bounds.1

end Direct300.S1346
