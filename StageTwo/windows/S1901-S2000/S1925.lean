import Direct300.Schedule

namespace Direct300.S1925

def slice : Slice := ⟨7092098382, 7095608533, 22399184126, 22410829136, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219385 := by decide +kernel

def plan : Schedule 7092098382 7095608533 22399184126 22410829136 :=
  .leaf slice bounds.1

end Direct300.S1925
