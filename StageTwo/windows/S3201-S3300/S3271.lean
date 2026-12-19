import Direct300.Schedule

namespace Direct300.S3271

def slice : Slice := ⟨11755546990, 11758974073, 38073366817, 38085011824, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214193 := by decide +kernel

def plan : Schedule 11755546990 11758974073 38073366817 38085011824 :=
  .leaf slice bounds.1

end Direct300.S3271
