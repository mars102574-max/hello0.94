import Direct300.Schedule

namespace Direct300.S3144

def slice : Slice := ⟨11319921594, 11323354749, 36594450618, 36606095628, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214573 := by decide +kernel

def plan : Schedule 11319921594 11323354749 36594450618 36606095628 :=
  .leaf slice bounds.1

end Direct300.S3144
