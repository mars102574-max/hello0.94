import Direct300.Schedule

namespace Direct300.S3399

def slice : Slice := ⟨12193838640, 12197259858, 39563928022, 39575573031, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213827 := by decide +kernel

def plan : Schedule 12193838640 12197259858 39563928022 39575573031 :=
  .leaf slice bounds.1

end Direct300.S3399
