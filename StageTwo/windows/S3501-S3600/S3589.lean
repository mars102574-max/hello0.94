import Direct300.Schedule

namespace Direct300.S3589

def slice : Slice := ⟨12843080216, 12846493158, 41776479813, 41788124825, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213309 := by decide +kernel

def plan : Schedule 12843080216 12846493158 41776479813 41788124825 :=
  .leaf slice bounds.1

end Direct300.S3589
