import Direct300.Schedule

namespace Direct300.S3134

def slice : Slice := ⟨11285587357, 11289021001, 36478000524, 36489645533, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214603 := by decide +kernel

def plan : Schedule 11285587357 11289021001 36478000524 36489645533 :=
  .leaf slice bounds.1

end Direct300.S3134
