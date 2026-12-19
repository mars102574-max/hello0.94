import Direct300.Schedule

namespace Direct300.S3577

def slice : Slice := ⟨12802121616, 12805535066, 41636739700, 41648384709, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213341 := by decide +kernel

def plan : Schedule 12802121616 12805535066 41636739700 41648384709 :=
  .leaf slice bounds.1

end Direct300.S3577
