import Direct300.Schedule

namespace Direct300.S3855

def slice : Slice := ⟨13749470241, 13752872362, 44874052321, 44885697332, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212633 := by decide +kernel

def plan : Schedule 13749470241 13752872362 44874052321 44885697332 :=
  .leaf slice bounds.1

end Direct300.S3855
