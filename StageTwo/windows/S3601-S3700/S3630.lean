import Direct300.Schedule

namespace Direct300.S3630

def slice : Slice := ⟨12982976267, 12986387485, 42253925200, 42265570210, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213202 := by decide +kernel

def plan : Schedule 12982976267 12986387485 42253925200 42265570210 :=
  .leaf slice bounds.1

end Direct300.S3630
