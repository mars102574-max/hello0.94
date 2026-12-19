import Direct300.Schedule

namespace Direct300.S7525

def slice : Slice := ⟨26032785771, 26036089530, 87607893611, 87619537564, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206485 := by decide +kernel

def plan : Schedule 26032785771 26036089530 87607893611 87619537564 :=
  .leaf slice bounds.1

end Direct300.S7525
