import Direct300.Schedule

namespace Direct300.S4381

def slice : Slice := ⟨15533828091, 15537210713, 50999316681, 51010960631, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211414 := by decide +kernel

def plan : Schedule 15533828091 15537210713 50999316681 51010960631 :=
  .leaf slice bounds.1

end Direct300.S4381
