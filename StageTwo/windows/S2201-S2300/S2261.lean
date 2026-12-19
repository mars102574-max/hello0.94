import Direct300.Schedule

namespace Direct300.S2261

def slice : Slice := ⟨8267091929, 8270576460, 26311907292, 26323552304, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217784 := by decide +kernel

def plan : Schedule 8267091929 8270576460 26311907292 26323552304 :=
  .leaf slice bounds.1

end Direct300.S2261
