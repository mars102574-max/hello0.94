import Direct300.Schedule

namespace Direct300.S3125

def slice : Slice := ⟨11254682352, 11258116438, 36373195438, 36384840447, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214631 := by decide +kernel

def plan : Schedule 11254682352 11258116438 36373195438 36384840447 :=
  .leaf slice bounds.1

end Direct300.S3125
