import Direct300.Schedule

namespace Direct300.S3419

def slice : Slice := ⟨12262254501, 12265674825, 39796828211, 39808473221, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213771 := by decide +kernel

def plan : Schedule 12262254501 12265674825 39796828211 39808473221 :=
  .leaf slice bounds.1

end Direct300.S3419
