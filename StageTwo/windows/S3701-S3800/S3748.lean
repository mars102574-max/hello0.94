import Direct300.Schedule

namespace Direct300.S3748

def slice : Slice := ⟨13385214874, 13388621247, 43628036313, 43639681323, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212899 := by decide +kernel

def plan : Schedule 13385214874 13388621247 43628036313 43639681323 :=
  .leaf slice bounds.1

end Direct300.S3748
