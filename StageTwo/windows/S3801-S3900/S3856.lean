import Direct300.Schedule

namespace Direct300.S3856

def slice : Slice := ⟨13752872362, 13756274443, 44885697332, 44897342340, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212631 := by decide +kernel

def plan : Schedule 13752872362 13756274443 44885697332 44897342340 :=
  .leaf slice bounds.1

end Direct300.S3856
