import Direct300.Schedule

namespace Direct300.S3155

def slice : Slice := ⟨11357683612, 11361116231, 36722545720, 36734190731, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214539 := by decide +kernel

def plan : Schedule 11357683612 11361116231 36722545720 36734190731 :=
  .leaf slice bounds.1

end Direct300.S3155
