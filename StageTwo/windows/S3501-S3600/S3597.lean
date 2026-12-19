import Direct300.Schedule

namespace Direct300.S3597

def slice : Slice := ⟨12870382564, 12873795167, 41869639891, 41881284899, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213288 := by decide +kernel

def plan : Schedule 12870382564 12873795167 41869639891 41881284899 :=
  .leaf slice bounds.1

end Direct300.S3597
