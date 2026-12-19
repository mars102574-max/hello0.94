import Direct300.Schedule

namespace Direct300.S4057

def slice : Slice := ⟨14435918743, 14439313176, 47226344226, 47237989238, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212153 := by decide +kernel

def plan : Schedule 14435918743 14439313176 47226344226 47237989238 :=
  .leaf slice bounds.1

end Direct300.S4057
