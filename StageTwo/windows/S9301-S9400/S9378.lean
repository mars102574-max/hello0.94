import Direct300.Schedule

namespace Direct300.S9378

def slice : Slice := ⟨32124732012, 32128004697, 109184131860, 109195775810, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204543 := by decide +kernel

def plan : Schedule 32124732012 32128004697 109184131860 109195775810 :=
  .leaf slice bounds.1

end Direct300.S9378
