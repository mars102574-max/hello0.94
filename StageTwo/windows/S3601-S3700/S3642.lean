import Direct300.Schedule

namespace Direct300.S3642

def slice : Slice := ⟨13023908125, 13027318843, 42393665312, 42405310324, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213170 := by decide +kernel

def plan : Schedule 13023908125 13027318843 42393665312 42405310324 :=
  .leaf slice bounds.1

end Direct300.S3642
