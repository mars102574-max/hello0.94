import Direct300.Schedule

namespace Direct300.S3077

def slice : Slice := ⟨11089788076, 11093224542, 35814234988, 35825879997, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214780 := by decide +kernel

def plan : Schedule 11089788076 11093224542 35814234988 35825879997 :=
  .leaf slice bounds.1

end Direct300.S3077
