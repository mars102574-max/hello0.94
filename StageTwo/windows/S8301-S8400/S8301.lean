import Direct300.Schedule

namespace Direct300.S8301

def slice : Slice := ⟨28591010521, 28594300354, 96643598353, 96655242300, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205615 := by decide +kernel

def plan : Schedule 28591010521 28594300354 96643598353 96655242300 :=
  .leaf slice bounds.1

end Direct300.S8301
