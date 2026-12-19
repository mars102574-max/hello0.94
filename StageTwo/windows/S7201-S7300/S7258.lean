import Direct300.Schedule

namespace Direct300.S7258

def slice : Slice := ⟨25149996144, 25153305056, 84498959121, 84510603068, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206807 := by decide +kernel

def plan : Schedule 25149996144 25153305056 84498959121 84510603068 :=
  .leaf slice bounds.1

end Direct300.S7258
