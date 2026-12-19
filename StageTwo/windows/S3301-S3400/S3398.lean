import Direct300.Schedule

namespace Direct300.S3398

def slice : Slice := ⟨12190417376, 12193838640, 39552283012, 39563928022, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213829 := by decide +kernel

def plan : Schedule 12190417376 12193838640 39552283012 39563928022 :=
  .leaf slice bounds.1

end Direct300.S3398
