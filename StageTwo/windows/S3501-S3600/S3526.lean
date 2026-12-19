import Direct300.Schedule

namespace Direct300.S3526

def slice : Slice := ⟨12627979082, 12631394714, 41042844221, 41054489229, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213477 := by decide +kernel

def plan : Schedule 12627979082 12631394714 41042844221 41054489229 :=
  .leaf slice bounds.1

end Direct300.S3526
