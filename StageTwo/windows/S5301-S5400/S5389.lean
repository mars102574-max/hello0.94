import Direct300.Schedule

namespace Direct300.S5389

def slice : Slice := ⟨18927515329, 18930867330, 62736417682, 62748061631, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209501 := by decide +kernel

def plan : Schedule 18927515329 18930867330 62736417682 62748061631 :=
  .leaf slice bounds.1

end Direct300.S5389
