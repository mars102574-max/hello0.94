import Direct300.Schedule

namespace Direct300.S7638

def slice : Slice := ⟨26405991277, 26409292913, 88923659896, 88935303847, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206353 := by decide +kernel

def plan : Schedule 26405991277 26409292913 88923659896 88935303847 :=
  .leaf slice bounds.1

end Direct300.S7638
