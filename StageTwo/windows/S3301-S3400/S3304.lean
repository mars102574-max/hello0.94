import Direct300.Schedule

namespace Direct300.S3304

def slice : Slice := ⟨11868616129, 11872041677, 38457652127, 38469297136, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214097 := by decide +kernel

def plan : Schedule 11868616129 11872041677 38457652127 38469297136 :=
  .leaf slice bounds.1

end Direct300.S3304
