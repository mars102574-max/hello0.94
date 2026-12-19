import Direct300.Schedule

namespace Direct300.S3010

def slice : Slice := ⟨10859430018, 10862869875, 35034019354, 35045664364, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214992 := by decide +kernel

def plan : Schedule 10859430018 10862869875 35034019354 35045664364 :=
  .leaf slice bounds.1

end Direct300.S3010
