import Direct300.Schedule

namespace Direct300.S1316

def slice : Slice := ⟨4936790335, 4940362549, 15307373383, 15319018393, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223264 := by decide +kernel

def plan : Schedule 4936790335 4940362549 15307373383 15319018393 :=
  .leaf slice bounds.1

end Direct300.S1316
