import Direct300.Schedule

namespace Direct300.S2424

def slice : Slice := ⟨8834170252, 8837643810, 28210043829, 28221688840, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217098 := by decide +kernel

def plan : Schedule 8834170252 8837643810 28210043829 28221688840 :=
  .leaf slice bounds.1

end Direct300.S2424
