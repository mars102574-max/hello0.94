import Direct300.Schedule

namespace Direct300.S4074

def slice : Slice := ⟨14493619063, 14497012867, 47424309388, 47435954396, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212113 := by decide +kernel

def plan : Schedule 14493619063 14497012867 47424309388 47435954396 :=
  .leaf slice bounds.1

end Direct300.S4074
