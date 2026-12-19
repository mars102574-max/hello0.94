import Direct300.Schedule

namespace Direct300.S4725

def slice : Slice := ⟨16695495748, 16698867129, 55004835276, 55016479225, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210712 := by decide +kernel

def plan : Schedule 16695495748 16698867129 55004835276 55016479225 :=
  .leaf slice bounds.1

end Direct300.S4725
