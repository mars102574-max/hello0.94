import Direct300.Schedule

namespace Direct300.S3478

def slice : Slice := ⟨12463977780, 12467395497, 40483883768, 40495528775, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213608 := by decide +kernel

def plan : Schedule 12463977780 12467395497 40483883768 40495528775 :=
  .leaf slice bounds.1

end Direct300.S3478
