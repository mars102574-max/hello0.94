import Direct300.Schedule

namespace Direct300.S5610

def slice : Slice := ⟨19667656035, 19671002156, 65309730501, 65321374450, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209133 := by decide +kernel

def plan : Schedule 19667656035 19671002156 65309730501 65321374450 :=
  .leaf slice bounds.1

end Direct300.S5610
