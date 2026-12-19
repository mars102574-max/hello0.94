import Direct300.Schedule

namespace Direct300.S3395

def slice : Slice := ⟨12180153317, 12183574715, 39517347985, 39528992994, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213838 := by decide +kernel

def plan : Schedule 12180153317 12183574715 39517347985 39528992994 :=
  .leaf slice bounds.1

end Direct300.S3395
