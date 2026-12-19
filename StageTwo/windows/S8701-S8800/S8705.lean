import Direct300.Schedule

namespace Direct300.S8705

def slice : Slice := ⟨29918741416, 29922024549, 101347753910, 101359397861, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205196 := by decide +kernel

def plan : Schedule 29918741416 29922024549 101347753910 101359397861 :=
  .leaf slice bounds.1

end Direct300.S8705
