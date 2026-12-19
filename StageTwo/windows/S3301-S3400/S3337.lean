import Direct300.Schedule

namespace Direct300.S3337

def slice : Slice := ⟨11981634859, 11985058887, 38841937440, 38853582445, 11645005⟩

theorem bounds : slice.Valid ∧ slice.pages = 214002 := by decide +kernel

def plan : Schedule 11981634859 11985058887 38841937440 38853582445 :=
  .leaf slice bounds.1

end Direct300.S3337
