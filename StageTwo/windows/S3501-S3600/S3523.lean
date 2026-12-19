import Direct300.Schedule

namespace Direct300.S3523

def slice : Slice := ⟨12617731927, 12621147689, 41007909189, 41019554202, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213486 := by decide +kernel

def plan : Schedule 12617731927 12621147689 41007909189 41019554202 :=
  .leaf slice bounds.1

end Direct300.S3523
