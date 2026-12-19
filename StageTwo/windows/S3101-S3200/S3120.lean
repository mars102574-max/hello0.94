import Direct300.Schedule

namespace Direct300.S3120

def slice : Slice := ⟨11237511185, 11240945517, 36314970392, 36326615402, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214646 := by decide +kernel

def plan : Schedule 11237511185 11240945517 36314970392 36326615402 :=
  .leaf slice bounds.1

end Direct300.S3120
