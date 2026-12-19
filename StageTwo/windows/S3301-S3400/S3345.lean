import Direct300.Schedule

namespace Direct300.S3345

def slice : Slice := ⟨12009025808, 12012449471, 38935097512, 38946742522, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213979 := by decide +kernel

def plan : Schedule 12009025808 12012449471 38935097512 38946742522 :=
  .leaf slice bounds.1

end Direct300.S3345
