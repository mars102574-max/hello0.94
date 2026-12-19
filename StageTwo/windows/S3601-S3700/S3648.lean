import Direct300.Schedule

namespace Direct300.S3648

def slice : Slice := ⟨13044371805, 13047782273, 42463535370, 42475180381, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213155 := by decide +kernel

def plan : Schedule 13044371805 13047782273 42463535370 42475180381 :=
  .leaf slice bounds.1

end Direct300.S3648
