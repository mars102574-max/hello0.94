import Direct300.Schedule

namespace Direct300.S5079

def slice : Slice := ⟨17887055827, 17890416533, 59126793367, 59138437316, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210045 := by decide +kernel

def plan : Schedule 17887055827 17890416533 59126793367 59138437316 :=
  .leaf slice bounds.1

end Direct300.S5079
