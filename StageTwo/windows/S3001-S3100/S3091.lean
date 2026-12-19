import Direct300.Schedule

namespace Direct300.S3091

def slice : Slice := ⟨11137894057, 11141329825, 35977265118, 35988910128, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214736 := by decide +kernel

def plan : Schedule 11137894057 11141329825 35977265118 35988910128 :=
  .leaf slice bounds.1

end Direct300.S3091
