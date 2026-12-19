import Direct300.Schedule

namespace Direct300.S4075

def slice : Slice := ⟨14497012867, 14500406634, 47435954396, 47447599405, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212111 := by decide +kernel

def plan : Schedule 14497012867 14500406634 47435954396 47447599405 :=
  .leaf slice bounds.1

end Direct300.S4075
