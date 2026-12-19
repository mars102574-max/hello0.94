import Direct300.Schedule

namespace Direct300.S3631

def slice : Slice := ⟨12986387485, 12989798661, 42265570210, 42277215221, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213199 := by decide +kernel

def plan : Schedule 12986387485 12989798661 42265570210 42277215221 :=
  .leaf slice bounds.1

end Direct300.S3631
