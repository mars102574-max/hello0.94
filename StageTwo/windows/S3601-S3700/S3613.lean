import Direct300.Schedule

namespace Direct300.S3613

def slice : Slice := ⟨12924979162, 12928391091, 42055960041, 42067605048, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213246 := by decide +kernel

def plan : Schedule 12924979162 12928391091 42055960041 42067605048 :=
  .leaf slice bounds.1

end Direct300.S3613
