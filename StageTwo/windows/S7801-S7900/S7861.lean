import Direct300.Schedule

namespace Direct300.S7861

def slice : Slice := ⟨27141799779, 27145097325, 91520260613, 91531904561, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206097 := by decide +kernel

def plan : Schedule 27141799779 27145097325 91520260613 91531904561 :=
  .leaf slice bounds.1

end Direct300.S7861
