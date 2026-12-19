import Direct300.Schedule

namespace Direct300.S7639

def slice : Slice := ⟨26409292913, 26412594530, 88935303847, 88946947794, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206352 := by decide +kernel

def plan : Schedule 26409292913 26412594530 88935303847 88946947794 :=
  .leaf slice bounds.1

end Direct300.S7639
