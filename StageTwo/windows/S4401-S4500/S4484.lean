import Direct300.Schedule

namespace Direct300.S4484

def slice : Slice := ⟨15882060735, 15885439894, 52198643468, 52210287420, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211198 := by decide +kernel

def plan : Schedule 15882060735 15885439894 52198643468 52210287420 :=
  .leaf slice bounds.1

end Direct300.S4484
