import Direct300.Schedule

namespace Direct300.S3286

def slice : Slice := ⟨11806948337, 11810374721, 38248041956, 38259686967, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214149 := by decide +kernel

def plan : Schedule 11806948337 11810374721 38248041956 38259686967 :=
  .leaf slice bounds.1

end Direct300.S3286
