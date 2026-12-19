import Direct300.Schedule

namespace Direct300.S7470

def slice : Slice := ⟨25851049843, 25854354647, 86967476395, 86979120346, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206551 := by decide +kernel

def plan : Schedule 25851049843 25854354647 86967476395 86979120346 :=
  .leaf slice bounds.1

end Direct300.S7470
