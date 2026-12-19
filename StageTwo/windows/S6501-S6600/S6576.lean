import Direct300.Schedule

namespace Direct300.S6576

def slice : Slice := ⟨22888568262, 22891891334, 76557785627, 76569429575, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207692 := by decide +kernel

def plan : Schedule 22888568262 22891891334 76557785627 76569429575 :=
  .leaf slice bounds.1

end Direct300.S6576
