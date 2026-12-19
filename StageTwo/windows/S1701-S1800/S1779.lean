import Direct300.Schedule

namespace Direct300.S1779

def slice : Slice := ⟨6578696445, 6582219292, 20699012750, 20710657758, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220178 := by decide +kernel

def plan : Schedule 6578696445 6582219292 20699012750 20710657758 :=
  .leaf slice bounds.1

end Direct300.S1779
