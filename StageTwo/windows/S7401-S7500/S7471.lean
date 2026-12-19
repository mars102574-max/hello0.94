import Direct300.Schedule

namespace Direct300.S7471

def slice : Slice := ⟨25854354647, 25857659431, 86979120346, 86990764294, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206549 := by decide +kernel

def plan : Schedule 25854354647 25857659431 86979120346 86990764294 :=
  .leaf slice bounds.1

end Direct300.S7471
