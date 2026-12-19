import Direct300.Schedule

namespace Direct300.S6864

def slice : Slice := ⟨23844721531, 23848038438, 79911243056, 79922887005, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207307 := by decide +kernel

def plan : Schedule 23844721531 23848038438 79911243056 79922887005 :=
  .leaf slice bounds.1

end Direct300.S6864
