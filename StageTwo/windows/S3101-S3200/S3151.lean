import Direct300.Schedule

namespace Direct300.S3151

def slice : Slice := ⟨11343952652, 11347385465, 36675965684, 36687610693, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214551 := by decide +kernel

def plan : Schedule 11343952652 11347385465 36675965684 36687610693 :=
  .leaf slice bounds.1

end Direct300.S3151
