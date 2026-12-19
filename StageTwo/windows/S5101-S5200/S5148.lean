import Direct300.Schedule

namespace Direct300.S5148

def slice : Slice := ⟨18118876834, 18122235554, 59930225875, 59941869826, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209920 := by decide +kernel

def plan : Schedule 18118876834 18122235554 59930225875 59941869826 :=
  .leaf slice bounds.1

end Direct300.S5148
