import Direct300.Schedule

namespace Direct300.S3477

def slice : Slice := ⟨12460560019, 12463977780, 40472238758, 40483883768, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213611 := by decide +kernel

def plan : Schedule 12460560019 12463977780 40472238758 40483883768 :=
  .leaf slice bounds.1

end Direct300.S3477
