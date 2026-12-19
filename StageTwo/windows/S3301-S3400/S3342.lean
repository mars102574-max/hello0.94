import Direct300.Schedule

namespace Direct300.S3342

def slice : Slice := ⟨11998754545, 12002178345, 38900162484, 38911807494, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213988 := by decide +kernel

def plan : Schedule 11998754545 12002178345 38900162484 38911807494 :=
  .leaf slice bounds.1

end Direct300.S3342
