import Direct300.Schedule

namespace Direct300.S3857

def slice : Slice := ⟨13756274443, 13759676486, 44897342340, 44908987350, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212628 := by decide +kernel

def plan : Schedule 13756274443 13759676486 44897342340 44908987350 :=
  .leaf slice bounds.1

end Direct300.S3857
