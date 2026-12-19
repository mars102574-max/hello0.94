import Direct300.Schedule

namespace Direct300.S3548

def slice : Slice := ⟨12703113047, 12706527733, 41299034427, 41310679435, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213418 := by decide +kernel

def plan : Schedule 12703113047 12706527733 41299034427 41310679435 :=
  .leaf slice bounds.1

end Direct300.S3548
