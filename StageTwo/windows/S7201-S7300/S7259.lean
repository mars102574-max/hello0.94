import Direct300.Schedule

namespace Direct300.S7259

def slice : Slice := ⟨25153305056, 25156613949, 84510603068, 84522247019, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206806 := by decide +kernel

def plan : Schedule 25153305056 25156613949 84510603068 84522247019 :=
  .leaf slice bounds.1

end Direct300.S7259
