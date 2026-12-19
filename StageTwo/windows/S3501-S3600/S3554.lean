import Direct300.Schedule

namespace Direct300.S3554

def slice : Slice := ⟨12723600524, 12727014953, 41368904486, 41380549492, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213402 := by decide +kernel

def plan : Schedule 12723600524 12727014953 41368904486 41380549492 :=
  .leaf slice bounds.1

end Direct300.S3554
