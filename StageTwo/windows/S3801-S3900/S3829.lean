import Direct300.Schedule

namespace Direct300.S3829

def slice : Slice := ⟨13661001332, 13664404474, 44571282079, 44582927087, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212697 := by decide +kernel

def plan : Schedule 13661001332 13664404474 44571282079 44582927087 :=
  .leaf slice bounds.1

end Direct300.S3829
