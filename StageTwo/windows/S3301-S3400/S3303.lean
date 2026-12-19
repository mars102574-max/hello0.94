import Direct300.Schedule

namespace Direct300.S3303

def slice : Slice := ⟨11865190535, 11868616129, 38446007118, 38457652127, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214100 := by decide +kernel

def plan : Schedule 11865190535 11868616129 38446007118 38457652127 :=
  .leaf slice bounds.1

end Direct300.S3303
