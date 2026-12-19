import Direct300.Schedule

namespace Direct300.S6889

def slice : Slice := ⟨23927637943, 23930954329, 80202341790, 80213985741, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207275 := by decide +kernel

def plan : Schedule 23927637943 23930954329 80202341790 80213985741 :=
  .leaf slice bounds.1

end Direct300.S6889
