import Direct300.Schedule

namespace Direct300.S0607

def slice : Slice := ⟨2365837452, 2369538505, 7058716067, 7070348036, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231316 := by decide +kernel

def plan : Schedule 2365837452 2369538505 7058716067 7070348036 :=
  .leaf slice bounds.1

end Direct300.S0607
