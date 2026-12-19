import Direct300.Schedule

namespace Direct300.S3349

def slice : Slice := ⟨12022720186, 12026143667, 38981677550, 38993322562, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213968 := by decide +kernel

def plan : Schedule 12022720186 12026143667 38981677550 38993322562 :=
  .leaf slice bounds.1

end Direct300.S3349
