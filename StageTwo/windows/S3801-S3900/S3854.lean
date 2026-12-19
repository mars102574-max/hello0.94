import Direct300.Schedule

namespace Direct300.S3854

def slice : Slice := ⟨13746068081, 13749470241, 44862407311, 44874052321, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212635 := by decide +kernel

def plan : Schedule 13746068081 13749470241 44862407311 44874052321 :=
  .leaf slice bounds.1

end Direct300.S3854
