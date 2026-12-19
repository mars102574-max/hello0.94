import Direct300.Schedule

namespace Direct300.S3587

def slice : Slice := ⟨12836254207, 12839667233, 41753189796, 41764834806, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213315 := by decide +kernel

def plan : Schedule 12836254207 12839667233 41753189796 41764834806 :=
  .leaf slice bounds.1

end Direct300.S3587
