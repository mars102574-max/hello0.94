import Direct300.Schedule

namespace Direct300.S3143

def slice : Slice := ⟨11316488390, 11319921594, 36582805607, 36594450618, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214576 := by decide +kernel

def plan : Schedule 11316488390 11319921594 36582805607 36594450618 :=
  .leaf slice bounds.1

end Direct300.S3143
