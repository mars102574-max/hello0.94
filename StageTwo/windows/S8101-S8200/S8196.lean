import Direct300.Schedule

namespace Direct300.S8196

def slice : Slice := ⟨28245482832, 28248774465, 95420983664, 95432627613, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205728 := by decide +kernel

def plan : Schedule 28245482832 28248774465 95420983664 95432627613 :=
  .leaf slice bounds.1

end Direct300.S8196
