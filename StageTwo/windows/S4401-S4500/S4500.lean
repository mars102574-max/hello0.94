import Direct300.Schedule

namespace Direct300.S4500

def slice : Slice := ⟨15936123288, 15939501916, 52384946661, 52396590610, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211165 := by decide +kernel

def plan : Schedule 15936123288 15939501916 52384946661 52396590610 :=
  .leaf slice bounds.1

end Direct300.S4500
