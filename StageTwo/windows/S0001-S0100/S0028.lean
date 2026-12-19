import Direct300.Schedule

namespace Direct300.S0028

def slice : Slice := ⟨126069429, 130435303, 317310510, 329005945, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 272868 := by decide +kernel

def plan : Schedule 126069429 130435303 317310510 329005945 :=
  .leaf slice bounds.1

end Direct300.S0028
