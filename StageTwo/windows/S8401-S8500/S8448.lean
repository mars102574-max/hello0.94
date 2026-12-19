import Direct300.Schedule

namespace Direct300.S8448

def slice : Slice := ⟨29074434562, 29077721917, 98355258915, 98366902863, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205460 := by decide +kernel

def plan : Schedule 29074434562 29077721917 98355258915 98366902863 :=
  .leaf slice bounds.1

end Direct300.S8448
