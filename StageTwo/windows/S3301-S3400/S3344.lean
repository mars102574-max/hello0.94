import Direct300.Schedule

namespace Direct300.S3344

def slice : Slice := ⟨12005602099, 12009025808, 38923452502, 38935097512, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213982 := by decide +kernel

def plan : Schedule 12005602099 12009025808 38923452502 38935097512 :=
  .leaf slice bounds.1

end Direct300.S3344
