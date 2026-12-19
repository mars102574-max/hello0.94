import Direct300.Schedule

namespace Direct300.S3445

def slice : Slice := ⟨12351168467, 12354587637, 40099598454, 40111243467, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213699 := by decide +kernel

def plan : Schedule 12351168467 12354587637 40099598454 40111243467 :=
  .leaf slice bounds.1

end Direct300.S3445
