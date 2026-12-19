import Direct300.Schedule

namespace Direct300.S8092

def slice : Slice := ⟨27903058318, 27906351758, 94210012927, 94221656875, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205840 := by decide +kernel

def plan : Schedule 27903058318 27906351758 94210012927 94221656875 :=
  .leaf slice bounds.1

end Direct300.S8092
