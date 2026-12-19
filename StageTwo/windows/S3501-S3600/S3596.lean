import Direct300.Schedule

namespace Direct300.S3596

def slice : Slice := ⟨12866969918, 12870382564, 41857994880, 41869639891, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213291 := by decide +kernel

def plan : Schedule 12866969918 12870382564 41857994880 41869639891 :=
  .leaf slice bounds.1

end Direct300.S3596
