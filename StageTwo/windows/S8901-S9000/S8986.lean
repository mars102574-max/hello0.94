import Direct300.Schedule

namespace Direct300.S8986

def slice : Slice := ⟨30840672952, 30843951620, 104619703693, 104631347644, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204917 := by decide +kernel

def plan : Schedule 30840672952 30843951620 104619703693 104631347644 :=
  .leaf slice bounds.1

end Direct300.S8986
