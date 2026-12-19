import Direct300.Schedule

namespace Direct300.S7754

def slice : Slice := ⟨26788857476, 26792156969, 90274358026, 90286001976, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206219 := by decide +kernel

def plan : Schedule 26788857476 26792156969 90274358026 90286001976 :=
  .leaf slice bounds.1

end Direct300.S7754
