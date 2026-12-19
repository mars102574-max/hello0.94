import Direct300.Schedule

namespace Direct300.S8507

def slice : Slice := ⟨29268360017, 29271646391, 99042251928, 99053895878, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205399 := by decide +kernel

def plan : Schedule 29268360017 29271646391 99042251928 99053895878 :=
  .leaf slice bounds.1

end Direct300.S8507
