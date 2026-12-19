import Direct300.Schedule

namespace Direct300.S3616

def slice : Slice := ⟨12935214825, 12938626629, 42090895067, 42102540078, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213238 := by decide +kernel

def plan : Schedule 12935214825 12938626629 42090895067 42102540078 :=
  .leaf slice bounds.1

end Direct300.S3616
