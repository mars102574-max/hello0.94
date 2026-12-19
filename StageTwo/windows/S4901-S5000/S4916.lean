import Direct300.Schedule

namespace Direct300.S4916

def slice : Slice := ⟨17338868505, 17342234023, 57228829613, 57240473564, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210345 := by decide +kernel

def plan : Schedule 17338868505 17342234023 57228829613 57240473564 :=
  .leaf slice bounds.1

end Direct300.S4916
