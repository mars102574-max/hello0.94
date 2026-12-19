import Direct300.Schedule

namespace Direct300.S3259

def slice : Slice := ⟨11714418333, 11717845979, 37933626703, 37945271711, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214228 := by decide +kernel

def plan : Schedule 11714418333 11717845979 37933626703 37945271711 :=
  .leaf slice bounds.1

end Direct300.S3259
