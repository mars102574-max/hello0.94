import Direct300.Schedule

namespace Direct300.S3292

def slice : Slice := ⟨11827505940, 11830932044, 38317912014, 38329557023, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214132 := by decide +kernel

def plan : Schedule 11827505940 11830932044 38317912014 38329557023 :=
  .leaf slice bounds.1

end Direct300.S3292
