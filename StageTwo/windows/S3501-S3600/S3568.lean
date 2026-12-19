import Direct300.Schedule

namespace Direct300.S3568

def slice : Slice := ⟨12771398655, 12774812488, 41531934615, 41543579627, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213365 := by decide +kernel

def plan : Schedule 12771398655 12774812488 41531934615 41543579627 :=
  .leaf slice bounds.1

end Direct300.S3568
