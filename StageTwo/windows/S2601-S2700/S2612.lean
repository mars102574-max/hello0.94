import Direct300.Schedule

namespace Direct300.S2612

def slice : Slice := ⟨9486090281, 9489552139, 30399305603, 30410950612, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216367 := by decide +kernel

def plan : Schedule 9486090281 9489552139 30399305603 30410950612 :=
  .leaf slice bounds.1

end Direct300.S2612
