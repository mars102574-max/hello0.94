import Direct300.Schedule

namespace Direct300.S5516

def slice : Slice := ⟨19353003705, 19356352296, 64215199255, 64226843205, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209287 := by decide +kernel

def plan : Schedule 19353003705 19356352296 64215199255 64226843205 :=
  .leaf slice bounds.1

end Direct300.S5516
