import Direct300.Schedule

namespace Direct300.S2625

def slice : Slice := ⟨9531089785, 9534550869, 30550690724, 30562335735, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216318 := by decide +kernel

def plan : Schedule 9531089785 9534550869 30550690724 30562335735 :=
  .leaf slice bounds.1

end Direct300.S2625
