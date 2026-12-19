import Direct300.Schedule

namespace Direct300.S3511

def slice : Slice := ⟨12576739419, 12580155700, 40868169078, 40879814089, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213518 := by decide +kernel

def plan : Schedule 12576739419 12580155700 40868169078 40879814089 :=
  .leaf slice bounds.1

end Direct300.S3511
