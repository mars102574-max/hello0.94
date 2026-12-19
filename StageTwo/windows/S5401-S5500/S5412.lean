import Direct300.Schedule

namespace Direct300.S5412

def slice : Slice := ⟨19004604485, 19007955862, 63004228519, 63015872469, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209462 := by decide +kernel

def plan : Schedule 19004604485 19007955862 63004228519 63015872469 :=
  .leaf slice bounds.1

end Direct300.S5412
