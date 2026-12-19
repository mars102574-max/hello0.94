import Direct300.Schedule

namespace Direct300.S3088

def slice : Slice := ⟨11127586455, 11131022372, 35942330090, 35953975098, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214745 := by decide +kernel

def plan : Schedule 11127586455 11131022372 35942330090 35953975098 :=
  .leaf slice bounds.1

end Direct300.S3088
