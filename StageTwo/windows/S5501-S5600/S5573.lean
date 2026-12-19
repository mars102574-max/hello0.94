import Direct300.Schedule

namespace Direct300.S5573

def slice : Slice := ⟨19543831213, 19547178301, 64878904373, 64890548324, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209193 := by decide +kernel

def plan : Schedule 19543831213 19547178301 64878904373 64890548324 :=
  .leaf slice bounds.1

end Direct300.S5573
