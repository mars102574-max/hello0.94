import Direct300.Schedule

namespace Direct300.S8489

def slice : Slice := ⟨29209202456, 29212489128, 98832660841, 98844304789, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205417 := by decide +kernel

def plan : Schedule 29209202456 29212489128 98832660841 98844304789 :=
  .leaf slice bounds.1

end Direct300.S8489
