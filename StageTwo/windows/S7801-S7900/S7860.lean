import Direct300.Schedule

namespace Direct300.S7860

def slice : Slice := ⟨27138502215, 27141799779, 91508616664, 91520260613, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206098 := by decide +kernel

def plan : Schedule 27138502215 27141799779 91508616664 91520260613 :=
  .leaf slice bounds.1

end Direct300.S7860
