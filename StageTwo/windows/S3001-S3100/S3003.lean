import Direct300.Schedule

namespace Direct300.S3003

def slice : Slice := ⟨10835349585, 10838789801, 34952504287, 34964149298, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215014 := by decide +kernel

def plan : Schedule 10835349585 10838789801 34952504287 34964149298 :=
  .leaf slice bounds.1

end Direct300.S3003
