import Direct300.Schedule

namespace Direct300.S9377

def slice : Slice := ⟨32121459312, 32124732012, 109172487911, 109184131860, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204544 := by decide +kernel

def plan : Schedule 32121459312 32124732012 109172487911 109184131860 :=
  .leaf slice bounds.1

end Direct300.S9377
