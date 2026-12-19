import Direct300.Schedule

namespace Direct300.S3174

def slice : Slice := ⟨11422895058, 11426326755, 36943800900, 36955445910, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214482 := by decide +kernel

def plan : Schedule 11422895058 11426326755 36943800900 36955445910 :=
  .leaf slice bounds.1

end Direct300.S3174
