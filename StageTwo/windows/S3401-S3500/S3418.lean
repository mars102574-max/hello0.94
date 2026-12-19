import Direct300.Schedule

namespace Direct300.S3418

def slice : Slice := ⟨12258834133, 12262254501, 39785183203, 39796828211, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213773 := by decide +kernel

def plan : Schedule 12258834133 12262254501 39785183203 39796828211 :=
  .leaf slice bounds.1

end Direct300.S3418
