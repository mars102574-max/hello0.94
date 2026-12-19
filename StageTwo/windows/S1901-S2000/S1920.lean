import Direct300.Schedule

namespace Direct300.S1920

def slice : Slice := ⟨7074546376, 7078056944, 22340959078, 22352604088, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219411 := by decide +kernel

def plan : Schedule 7074546376 7078056944 22340959078 22352604088 :=
  .leaf slice bounds.1

end Direct300.S1920
