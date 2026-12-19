import Direct300.Schedule

namespace Direct300.S3887

def slice : Slice := ⟨13858318748, 13861719622, 45246692622, 45258337632, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212555 := by decide +kernel

def plan : Schedule 13858318748 13861719622 45246692622 45258337632 :=
  .leaf slice bounds.1

end Direct300.S3887
