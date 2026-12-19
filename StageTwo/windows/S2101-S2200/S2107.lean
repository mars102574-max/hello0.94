import Direct300.Schedule

namespace Direct300.S2107

def slice : Slice := ⟨7729618201, 7733113920, 24518575841, 24530220851, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218483 := by decide +kernel

def plan : Schedule 7729618201 7733113920 24518575841 24530220851 :=
  .leaf slice bounds.1

end Direct300.S2107
