import Direct300.Schedule

namespace Direct300.S4877

def slice : Slice := ⟨17207589811, 17210956506, 56774715586, 56786359538, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210419 := by decide +kernel

def plan : Schedule 17207589811 17210956506 56774715586 56786359538 :=
  .leaf slice bounds.1

end Direct300.S4877
