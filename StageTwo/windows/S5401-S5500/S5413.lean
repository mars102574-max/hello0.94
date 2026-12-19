import Direct300.Schedule

namespace Direct300.S5413

def slice : Slice := ⟨19007955862, 19011307212, 63015872469, 63027516418, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209460 := by decide +kernel

def plan : Schedule 19007955862 19011307212 63015872469 63027516418 :=
  .leaf slice bounds.1

end Direct300.S5413
