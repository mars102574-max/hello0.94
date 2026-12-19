import Direct300.Schedule

namespace Direct300.S8077

def slice : Slice := ⟨27853654610, 27856948313, 94035353685, 94046997634, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205857 := by decide +kernel

def plan : Schedule 27853654610 27856948313 94035353685 94046997634 :=
  .leaf slice bounds.1

end Direct300.S8077
