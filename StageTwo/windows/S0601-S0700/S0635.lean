import Direct300.Schedule

namespace Direct300.S0635

def slice : Slice := ⟨2469357990, 2473051040, 7384411217, 7396043184, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 230816 := by decide +kernel

def plan : Schedule 2469357990 2473051040 7384411217 7396043184 :=
  .leaf slice bounds.1

end Direct300.S0635
