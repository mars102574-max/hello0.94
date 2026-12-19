import Direct300.Schedule

namespace Direct300.S6348

def slice : Slice := ⟨22130328379, 22133656544, 73902965162, 73914609113, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208011 := by decide +kernel

def plan : Schedule 22130328379 22133656544 73902965162 73914609113 :=
  .leaf slice bounds.1

end Direct300.S6348
