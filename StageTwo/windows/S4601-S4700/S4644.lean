import Direct300.Schedule

namespace Direct300.S4644

def slice : Slice := ⟨16422309037, 16425682983, 54061675373, 54073319323, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210872 := by decide +kernel

def plan : Schedule 16422309037 16425682983 54061675373 54073319323 :=
  .leaf slice bounds.1

end Direct300.S4644
