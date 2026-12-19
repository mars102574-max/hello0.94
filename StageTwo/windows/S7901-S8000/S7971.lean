import Direct300.Schedule

namespace Direct300.S7971

def slice : Slice := ⟨27504422166, 27507717741, 92801095046, 92812738995, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205974 := by decide +kernel

def plan : Schedule 27504422166 27507717741 92801095046 92812738995 :=
  .leaf slice bounds.1

end Direct300.S7971
