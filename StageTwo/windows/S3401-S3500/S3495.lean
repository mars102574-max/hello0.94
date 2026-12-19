import Direct300.Schedule

namespace Direct300.S3495

def slice : Slice := ⟨12522073032, 12525490007, 40681848927, 40693493936, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213561 := by decide +kernel

def plan : Schedule 12522073032 12525490007 40681848927 40693493936 :=
  .leaf slice bounds.1

end Direct300.S3495
