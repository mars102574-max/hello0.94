import Direct300.Schedule

namespace Direct300.S3105

def slice : Slice := ⟨11185990284, 11189425357, 36140295251, 36151940261, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214693 := by decide +kernel

def plan : Schedule 11185990284 11189425357 36140295251 36151940261 :=
  .leaf slice bounds.1

end Direct300.S3105
