import Direct300.Schedule

namespace Direct300.S4922

def slice : Slice := ⟨17359061160, 17362426498, 57298693308, 57310337259, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210334 := by decide +kernel

def plan : Schedule 17359061160 17362426498 57298693308 57310337259 :=
  .leaf slice bounds.1

end Direct300.S4922
