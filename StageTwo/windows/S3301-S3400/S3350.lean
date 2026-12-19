import Direct300.Schedule

namespace Direct300.S3350

def slice : Slice := ⟨12026143667, 12029567102, 38993322562, 39004967572, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213965 := by decide +kernel

def plan : Schedule 12026143667 12029567102 38993322562 39004967572 :=
  .leaf slice bounds.1

end Direct300.S3350
