import Direct300.Schedule

namespace Direct300.S3087

def slice : Slice := ⟨11124150488, 11127586455, 35930685079, 35942330090, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214748 := by decide +kernel

def plan : Schedule 11124150488 11127586455 35930685079 35942330090 :=
  .leaf slice bounds.1

end Direct300.S3087
