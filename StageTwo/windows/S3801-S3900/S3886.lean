import Direct300.Schedule

namespace Direct300.S3886

def slice : Slice := ⟨13854917836, 13858318748, 45235047615, 45246692622, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212557 := by decide +kernel

def plan : Schedule 13854917836 13858318748 45235047615 45246692622 :=
  .leaf slice bounds.1

end Direct300.S3886
