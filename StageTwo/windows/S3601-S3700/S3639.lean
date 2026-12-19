import Direct300.Schedule

namespace Direct300.S3639

def slice : Slice := ⟨13013675724, 13017086566, 42358730286, 42370375295, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213178 := by decide +kernel

def plan : Schedule 13013675724 13017086566 42358730286 42370375295 :=
  .leaf slice bounds.1

end Direct300.S3639
