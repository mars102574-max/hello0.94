import Direct300.Schedule

namespace Direct300.S3860

def slice : Slice := ⟨13766480453, 13769882379, 44932277367, 44943922380, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212621 := by decide +kernel

def plan : Schedule 13766480453 13769882379 44932277367 44943922380 :=
  .leaf slice bounds.1

end Direct300.S3860
