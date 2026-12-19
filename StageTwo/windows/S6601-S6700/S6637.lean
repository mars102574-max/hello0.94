import Direct300.Schedule

namespace Direct300.S6637

def slice : Slice := ⟨23091235714, 23094557457, 77268066539, 77279710490, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207609 := by decide +kernel

def plan : Schedule 23091235714 23094557457 77268066539 77279710490 :=
  .leaf slice bounds.1

end Direct300.S6637
