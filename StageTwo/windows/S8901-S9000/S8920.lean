import Direct300.Schedule

namespace Direct300.S8920

def slice : Slice := ⟨30624246272, 30627525975, 103851203034, 103862846984, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204982 := by decide +kernel

def plan : Schedule 30624246272 30627525975 103851203034 103862846984 :=
  .leaf slice bounds.1

end Direct300.S8920
