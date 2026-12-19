import Direct300.Schedule

namespace Direct300.S3614

def slice : Slice := ⟨12928391091, 12931802979, 42067605048, 42079250059, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213243 := by decide +kernel

def plan : Schedule 12928391091 12931802979 42067605048 42079250059 :=
  .leaf slice bounds.1

end Direct300.S3614
