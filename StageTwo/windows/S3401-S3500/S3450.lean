import Direct300.Schedule

namespace Direct300.S3450

def slice : Slice := ⟨12368263871, 12371682820, 40157823501, 40169468514, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213685 := by decide +kernel

def plan : Schedule 12368263871 12371682820 40157823501 40169468514 :=
  .leaf slice bounds.1

end Direct300.S3450
