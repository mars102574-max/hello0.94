import Direct300.Schedule

namespace Direct300.S3490

def slice : Slice := ⟨12504987503, 12508404696, 40623623881, 40635268891, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213575 := by decide +kernel

def plan : Schedule 12504987503 12508404696 40623623881 40635268891 :=
  .leaf slice bounds.1

end Direct300.S3490
