import Direct300.Schedule

namespace Direct300.S4284

def slice : Slice := ⟨15205523803, 15208910077, 49869761367, 49881406377, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211643 := by decide +kernel

def plan : Schedule 15205523803 15208910077 49869761367 49881406377 :=
  .leaf slice bounds.1

end Direct300.S4284
