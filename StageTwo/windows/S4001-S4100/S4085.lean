import Direct300.Schedule

namespace Direct300.S4085

def slice : Slice := ⟨14530948884, 14534342283, 47552404492, 47564049500, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212088 := by decide +kernel

def plan : Schedule 14530948884 14534342283 47552404492 47564049500 :=
  .leaf slice bounds.1

end Direct300.S4085
