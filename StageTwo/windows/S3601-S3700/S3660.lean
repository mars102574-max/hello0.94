import Direct300.Schedule

namespace Direct300.S3660

def slice : Slice := ⟨13085294678, 13088704648, 42603275483, 42614920493, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213124 := by decide +kernel

def plan : Schedule 13085294678 13088704648 42603275483 42614920493 :=
  .leaf slice bounds.1

end Direct300.S3660
