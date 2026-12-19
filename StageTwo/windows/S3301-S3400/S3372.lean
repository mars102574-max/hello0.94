import Direct300.Schedule

namespace Direct300.S3372

def slice : Slice := ⟨12101448727, 12104871162, 39249512768, 39261157777, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213903 := by decide +kernel

def plan : Schedule 12101448727 12104871162 39249512768 39261157777 :=
  .leaf slice bounds.1

end Direct300.S3372
