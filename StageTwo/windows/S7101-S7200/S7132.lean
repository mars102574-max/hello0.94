import Direct300.Schedule

namespace Direct300.S7132

def slice : Slice := ⟨24732914623, 24736226040, 83031821496, 83043465445, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206964 := by decide +kernel

def plan : Schedule 24732914623 24736226040 83031821496 83043465445 :=
  .leaf slice bounds.1

end Direct300.S7132
