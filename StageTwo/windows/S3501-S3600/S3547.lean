import Direct300.Schedule

namespace Direct300.S3547

def slice : Slice := ⟨12699698317, 12703113047, 41287389416, 41299034427, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213421 := by decide +kernel

def plan : Schedule 12699698317 12703113047 41287389416 41299034427 :=
  .leaf slice bounds.1

end Direct300.S3547
