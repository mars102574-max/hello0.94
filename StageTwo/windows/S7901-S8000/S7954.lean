import Direct300.Schedule

namespace Direct300.S7954

def slice : Slice := ⟨27448394667, 27451690545, 92603147907, 92614791857, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205993 := by decide +kernel

def plan : Schedule 27448394667 27451690545 92603147907 92614791857 :=
  .leaf slice bounds.1

end Direct300.S7954
