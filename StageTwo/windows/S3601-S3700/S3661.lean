import Direct300.Schedule

namespace Direct300.S3661

def slice : Slice := ⟨13088704648, 13092114576, 42614920493, 42626565502, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213121 := by decide +kernel

def plan : Schedule 13088704648 13092114576 42614920493 42626565502 :=
  .leaf slice bounds.1

end Direct300.S3661
