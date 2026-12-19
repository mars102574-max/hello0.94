import Direct300.Schedule

namespace Direct300.S4876

def slice : Slice := ⟨17204223086, 17207589811, 56763071637, 56774715586, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210421 := by decide +kernel

def plan : Schedule 17204223086 17207589811 56763071637 56774715586 :=
  .leaf slice bounds.1

end Direct300.S4876
