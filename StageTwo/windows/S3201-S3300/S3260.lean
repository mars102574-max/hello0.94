import Direct300.Schedule

namespace Direct300.S3260

def slice : Slice := ⟨11717845979, 11721273578, 37945271711, 37956916721, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214225 := by decide +kernel

def plan : Schedule 11717845979 11721273578 37945271711 37956916721 :=
  .leaf slice bounds.1

end Direct300.S3260
