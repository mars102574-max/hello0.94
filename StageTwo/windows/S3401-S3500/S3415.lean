import Direct300.Schedule

namespace Direct300.S3415

def slice : Slice := ⟨12248572760, 12251993262, 39750248174, 39761893182, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213782 := by decide +kernel

def plan : Schedule 12248572760 12251993262 39750248174 39761893182 :=
  .leaf slice bounds.1

end Direct300.S3415
