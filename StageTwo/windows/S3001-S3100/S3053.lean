import Direct300.Schedule

namespace Direct300.S3053

def slice : Slice := ⟨11007297845, 11010735516, 35534754761, 35546399770, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214855 := by decide +kernel

def plan : Schedule 11007297845 11010735516 35534754761 35546399770 :=
  .leaf slice bounds.1

end Direct300.S3053
