import Direct300.Schedule

namespace Direct300.S8626

def slice : Slice := ⟨29659322689, 29662607105, 100427881910, 100439525859, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205276 := by decide +kernel

def plan : Schedule 29659322689 29662607105 100427881910 100439525859 :=
  .leaf slice bounds.1

end Direct300.S8626
