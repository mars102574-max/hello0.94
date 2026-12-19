import Direct300.Schedule

namespace Direct300.S4831

def slice : Slice := ⟨17052688982, 17056057078, 56239093912, 56250737862, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210506 := by decide +kernel

def plan : Schedule 17052688982 17056057078 56239093912 56250737862 :=
  .leaf slice bounds.1

end Direct300.S4831
