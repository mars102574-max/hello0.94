import Direct300.Schedule

namespace Direct300.S3427

def slice : Slice := ⟨12289615844, 12293035812, 39889988286, 39901633297, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213748 := by decide +kernel

def plan : Schedule 12289615844 12293035812 39889988286 39901633297 :=
  .leaf slice bounds.1

end Direct300.S3427
