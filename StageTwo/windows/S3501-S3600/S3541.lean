import Direct300.Schedule

namespace Direct300.S3541

def slice : Slice := ⟨12679209041, 12682624028, 41217519360, 41229164372, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213437 := by decide +kernel

def plan : Schedule 12679209041 12682624028 41217519360 41229164372 :=
  .leaf slice bounds.1

end Direct300.S3541
