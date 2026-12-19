import Direct300.Schedule

namespace Direct300.S7579

def slice : Slice := ⟨26211161686, 26214464426, 88236666880, 88248310830, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206422 := by decide +kernel

def plan : Schedule 26211161686 26214464426 88236666880 88248310830 :=
  .leaf slice bounds.1

end Direct300.S7579
