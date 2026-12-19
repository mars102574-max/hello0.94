import Direct300.Schedule

namespace Direct300.S3011

def slice : Slice := ⟨10862869875, 10866309681, 35045664364, 35057309375, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214988 := by decide +kernel

def plan : Schedule 10862869875 10866309681 35045664364 35057309375 :=
  .leaf slice bounds.1

end Direct300.S3011
