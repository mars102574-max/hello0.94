import Direct300.Schedule

namespace Direct300.S3074

def slice : Slice := ⟨11079478377, 11082914993, 35779299958, 35790944966, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214789 := by decide +kernel

def plan : Schedule 11079478377 11082914993 35779299958 35790944966 :=
  .leaf slice bounds.1

end Direct300.S3074
