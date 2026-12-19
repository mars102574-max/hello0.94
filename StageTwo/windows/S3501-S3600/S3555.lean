import Direct300.Schedule

namespace Direct300.S3555

def slice : Slice := ⟨12727014953, 12730429340, 41380549492, 41392194502, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213400 := by decide +kernel

def plan : Schedule 12727014953 12730429340 41380549492 41392194502 :=
  .leaf slice bounds.1

end Direct300.S3555
