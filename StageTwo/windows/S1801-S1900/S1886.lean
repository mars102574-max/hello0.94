import Direct300.Schedule

namespace Direct300.S1886

def slice : Slice := ⟨6955137014, 6958650451, 21945028756, 21956673765, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219590 := by decide +kernel

def plan : Schedule 6955137014 6958650451 21945028756 21956673765 :=
  .leaf slice bounds.1

end Direct300.S1886
