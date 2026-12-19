import Direct300.Schedule

namespace Direct300.S1019

def slice : Slice := ⟨3870446159, 3874057257, 11851087550, 11862719520, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225694 := by decide +kernel

def plan : Schedule 3870446159 3874057257 11851087550 11862719520 :=
  .leaf slice bounds.1

end Direct300.S1019
