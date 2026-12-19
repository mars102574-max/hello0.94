import Direct300.Schedule

namespace Direct300.S2170

def slice : Slice := ⟨7949702570, 7953193607, 25252211436, 25263856444, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218190 := by decide +kernel

def plan : Schedule 7949702570 7953193607 25252211436 25263856444 :=
  .leaf slice bounds.1

end Direct300.S2170
