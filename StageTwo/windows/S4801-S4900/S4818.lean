import Direct300.Schedule

namespace Direct300.S4818

def slice : Slice := ⟨17008900945, 17012269440, 56087722571, 56099366521, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210531 := by decide +kernel

def plan : Schedule 17008900945 17012269440 56087722571 56099366521 :=
  .leaf slice bounds.1

end Direct300.S4818
