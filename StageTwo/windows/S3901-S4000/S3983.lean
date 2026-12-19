import Direct300.Schedule

namespace Direct300.S3983

def slice : Slice := ⟨14184627329, 14188024529, 46364613527, 46376258537, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212325 := by decide +kernel

def plan : Schedule 14184627329 14188024529 46364613527 46376258537 :=
  .leaf slice bounds.1

end Direct300.S3983
