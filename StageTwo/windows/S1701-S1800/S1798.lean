import Direct300.Schedule

namespace Direct300.S1798

def slice : Slice := ⟨6645615074, 6649136206, 20920267928, 20931912938, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220071 := by decide +kernel

def plan : Schedule 6645615074 6649136206 20920267928 20931912938 :=
  .leaf slice bounds.1

end Direct300.S1798
