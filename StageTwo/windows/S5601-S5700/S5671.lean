import Direct300.Schedule

namespace Direct300.S5671

def slice : Slice := ⟨19871721954, 19875066496, 66020011415, 66031655363, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209034 := by decide +kernel

def plan : Schedule 19871721954 19875066496 66020011415 66031655363 :=
  .leaf slice bounds.1

end Direct300.S5671
