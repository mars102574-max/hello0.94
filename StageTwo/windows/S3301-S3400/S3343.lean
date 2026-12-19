import Direct300.Schedule

namespace Direct300.S3343

def slice : Slice := ⟨12002178345, 12005602099, 38911807494, 38923452502, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213985 := by decide +kernel

def plan : Schedule 12002178345 12005602099 38911807494 38923452502 :=
  .leaf slice bounds.1

end Direct300.S3343
