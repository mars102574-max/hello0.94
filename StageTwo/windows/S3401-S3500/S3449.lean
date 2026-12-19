import Direct300.Schedule

namespace Direct300.S3449

def slice : Slice := ⟨12364844879, 12368263871, 40146178494, 40157823501, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213687 := by decide +kernel

def plan : Schedule 12364844879 12368263871 40146178494 40157823501 :=
  .leaf slice bounds.1

end Direct300.S3449
