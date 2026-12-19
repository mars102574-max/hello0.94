import Direct300.Schedule

namespace Direct300.S3489

def slice : Slice := ⟨12501570266, 12504987503, 40611978871, 40623623881, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213578 := by decide +kernel

def plan : Schedule 12501570266 12504987503 40611978871 40623623881 :=
  .leaf slice bounds.1

end Direct300.S3489
