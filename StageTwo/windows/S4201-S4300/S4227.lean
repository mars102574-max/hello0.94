import Direct300.Schedule

namespace Direct300.S4227

def slice : Slice := ⟨15012448238, 15015836516, 49205995828, 49217640840, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211768 := by decide +kernel

def plan : Schedule 15012448238 15015836516 49205995828 49217640840 :=
  .leaf slice bounds.1

end Direct300.S4227
