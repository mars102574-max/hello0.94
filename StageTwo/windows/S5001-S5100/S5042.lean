import Direct300.Schedule

namespace Direct300.S5042

def slice : Slice := ⟨17762689260, 17766051044, 58695967238, 58707611189, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210112 := by decide +kernel

def plan : Schedule 17762689260 17766051044 58695967238 58707611189 :=
  .leaf slice bounds.1

end Direct300.S5042
