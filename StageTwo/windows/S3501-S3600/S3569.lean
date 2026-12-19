import Direct300.Schedule

namespace Direct300.S3569

def slice : Slice := ⟨12774812488, 12778226278, 41543579627, 41555224636, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213362 := by decide +kernel

def plan : Schedule 12774812488 12778226278 41543579627 41555224636 :=
  .leaf slice bounds.1

end Direct300.S3569
