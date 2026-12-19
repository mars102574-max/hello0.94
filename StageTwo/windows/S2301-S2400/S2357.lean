import Direct300.Schedule

namespace Direct300.S2357

def slice : Slice := ⟨8601292715, 8604770682, 27429828198, 27441473207, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217373 := by decide +kernel

def plan : Schedule 8601292715 8604770682 27429828198 27441473207 :=
  .leaf slice bounds.1

end Direct300.S2357
