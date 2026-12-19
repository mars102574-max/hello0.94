import Direct300.Schedule

namespace Direct300.S3863

def slice : Slice := ⟨13776686112, 13780087920, 44967212398, 44978857408, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212613 := by decide +kernel

def plan : Schedule 13776686112 13780087920 44967212398 44978857408 :=
  .leaf slice bounds.1

end Direct300.S3863
