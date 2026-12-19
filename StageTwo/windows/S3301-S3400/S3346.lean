import Direct300.Schedule

namespace Direct300.S3346

def slice : Slice := ⟨12012449471, 12015873088, 38946742522, 38958387530, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213977 := by decide +kernel

def plan : Schedule 12012449471 12015873088 38946742522 38958387530 :=
  .leaf slice bounds.1

end Direct300.S3346
