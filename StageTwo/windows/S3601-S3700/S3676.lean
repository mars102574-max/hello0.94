import Direct300.Schedule

namespace Direct300.S3676

def slice : Slice := ⟨13139849235, 13143258544, 42789595634, 42801240643, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213082 := by decide +kernel

def plan : Schedule 13139849235 13143258544 42789595634 42801240643 :=
  .leaf slice bounds.1

end Direct300.S3676
