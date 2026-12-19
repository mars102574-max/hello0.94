import Direct300.Schedule

namespace Direct300.S3396

def slice : Slice := ⟨12183574715, 12186996068, 39528992994, 39540638002, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213835 := by decide +kernel

def plan : Schedule 12183574715 12186996068 39528992994 39540638002 :=
  .leaf slice bounds.1

end Direct300.S3396
