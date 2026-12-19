import Direct300.Schedule

namespace Direct300.S3649

def slice : Slice := ⟨13047782273, 13051192699, 42475180381, 42486825390, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213152 := by decide +kernel

def plan : Schedule 13047782273 13051192699 42475180381 42486825390 :=
  .leaf slice bounds.1

end Direct300.S3649
