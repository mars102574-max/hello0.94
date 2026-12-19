import Direct300.Schedule

namespace Direct300.S4058

def slice : Slice := ⟨14439313176, 14442707571, 47237989238, 47249634245, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212150 := by decide +kernel

def plan : Schedule 14439313176 14442707571 47237989238 47249634245 :=
  .leaf slice bounds.1

end Direct300.S4058
