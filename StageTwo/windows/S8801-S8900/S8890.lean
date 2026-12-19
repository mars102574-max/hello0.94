import Direct300.Schedule

namespace Direct300.S8890

def slice : Slice := ⟨30525847867, 30529128043, 103501884550, 103513528500, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205011 := by decide +kernel

def plan : Schedule 30525847867 30529128043 103501884550 103513528500 :=
  .leaf slice bounds.1

end Direct300.S8890
