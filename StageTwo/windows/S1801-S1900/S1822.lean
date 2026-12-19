import Direct300.Schedule

namespace Direct300.S1822

def slice : Slice := ⟨6730097584, 6733616577, 21199748153, 21211393162, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219938 := by decide +kernel

def plan : Schedule 6730097584 6733616577 21199748153 21211393162 :=
  .leaf slice bounds.1

end Direct300.S1822
