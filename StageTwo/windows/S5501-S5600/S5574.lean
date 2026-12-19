import Direct300.Schedule

namespace Direct300.S5574

def slice : Slice := ⟨19547178301, 19550525362, 64890548324, 64902192271, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209192 := by decide +kernel

def plan : Schedule 19547178301 19550525362 64890548324 64902192271 :=
  .leaf slice bounds.1

end Direct300.S5574
