import Direct300.Schedule

namespace Direct300.S3258

def slice : Slice := ⟨11710990640, 11714418333, 37921981693, 37933626703, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214231 := by decide +kernel

def plan : Schedule 11710990640 11714418333 37921981693 37933626703 :=
  .leaf slice bounds.1

end Direct300.S3258
