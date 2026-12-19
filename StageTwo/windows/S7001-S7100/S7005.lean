import Direct300.Schedule

namespace Direct300.S7005

def slice : Slice := ⟨24312200504, 24315514495, 81553039921, 81564683872, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207125 := by decide +kernel

def plan : Schedule 24312200504 24315514495 81553039921 81564683872 :=
  .leaf slice bounds.1

end Direct300.S7005
