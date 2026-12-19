import Direct300.Schedule

namespace Direct300.S9032

def slice : Slice := ⟨30991475519, 30994753470, 105155325366, 105166969315, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204872 := by decide +kernel

def plan : Schedule 30991475519 30994753470 105155325366 105166969315 :=
  .leaf slice bounds.1

end Direct300.S9032
