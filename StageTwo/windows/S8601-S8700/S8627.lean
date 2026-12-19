import Direct300.Schedule

namespace Direct300.S8627

def slice : Slice := ⟨29662607105, 29665891504, 100439525859, 100451169806, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205275 := by decide +kernel

def plan : Schedule 29662607105 29665891504 100439525859 100451169806 :=
  .leaf slice bounds.1

end Direct300.S8627
