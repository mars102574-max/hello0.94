import Direct300.Schedule

namespace Direct300.S3894

def slice : Slice := ⟨13882124052, 13885524655, 45328207690, 45339852701, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212538 := by decide +kernel

def plan : Schedule 13882124052 13885524655 45328207690 45339852701 :=
  .leaf slice bounds.1

end Direct300.S3894
