import Direct300.Schedule

namespace Direct300.S3677

def slice : Slice := ⟨13143258544, 13146667812, 42801240643, 42812885654, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213080 := by decide +kernel

def plan : Schedule 13143258544 13146667812 42801240643 42812885654 :=
  .leaf slice bounds.1

end Direct300.S3677
