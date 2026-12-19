import Direct300.Schedule

namespace Direct300.S8439

def slice : Slice := ⟨29044847613, 29048135119, 98250463369, 98262107320, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205470 := by decide +kernel

def plan : Schedule 29044847613 29048135119 98250463369 98262107320 :=
  .leaf slice bounds.1

end Direct300.S8439
