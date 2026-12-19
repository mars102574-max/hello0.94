import Direct300.Schedule

namespace Direct300.S3540

def slice : Slice := ⟨12675794011, 12679209041, 41205874351, 41217519360, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213440 := by decide +kernel

def plan : Schedule 12675794011 12679209041 41205874351 41217519360 :=
  .leaf slice bounds.1

end Direct300.S3540
