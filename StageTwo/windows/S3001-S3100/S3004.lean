import Direct300.Schedule

namespace Direct300.S3004

def slice : Slice := ⟨10838789801, 10842229966, 34964149298, 34975794309, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215011 := by decide +kernel

def plan : Schedule 10838789801 10842229966 34964149298 34975794309 :=
  .leaf slice bounds.1

end Direct300.S3004
