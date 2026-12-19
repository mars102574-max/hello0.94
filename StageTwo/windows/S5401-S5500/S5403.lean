import Direct300.Schedule

namespace Direct300.S5403

def slice : Slice := ⟨18974440872, 18977792493, 62899432973, 62911076922, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209477 := by decide +kernel

def plan : Schedule 18974440872 18977792493 62899432973 62911076922 :=
  .leaf slice bounds.1

end Direct300.S5403
