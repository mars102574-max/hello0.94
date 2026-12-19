import Direct300.Schedule

namespace Direct300.S3513

def slice : Slice := ⟨12583571937, 12586988130, 40891459098, 40903104105, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213513 := by decide +kernel

def plan : Schedule 12583571937 12586988130 40891459098 40903104105 :=
  .leaf slice bounds.1

end Direct300.S3513
