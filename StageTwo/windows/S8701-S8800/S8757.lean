import Direct300.Schedule

namespace Direct300.S8757

def slice : Slice := ⟨30089442918, 30092725212, 101953239281, 101964883228, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205144 := by decide +kernel

def plan : Schedule 30089442918 30092725212 101953239281 101964883228 :=
  .leaf slice bounds.1

end Direct300.S8757
