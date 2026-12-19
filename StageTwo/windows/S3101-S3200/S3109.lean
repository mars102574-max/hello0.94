import Direct300.Schedule

namespace Direct300.S3109

def slice : Slice := ⟨11199730278, 11203165153, 36186875290, 36198520299, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214680 := by decide +kernel

def plan : Schedule 11199730278 11203165153 36186875290 36198520299 :=
  .leaf slice bounds.1

end Direct300.S3109
