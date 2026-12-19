import Direct300.Schedule

namespace Direct300.S1706

def slice : Slice := ⟨6321279568, 6324809197, 19848927059, 19860572071, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220602 := by decide +kernel

def plan : Schedule 6321279568 6324809197 19848927059 19860572071 :=
  .leaf slice bounds.1

end Direct300.S1706
