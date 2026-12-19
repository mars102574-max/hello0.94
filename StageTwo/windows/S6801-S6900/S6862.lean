import Direct300.Schedule

namespace Direct300.S6862

def slice : Slice := ⟨23838087654, 23841404603, 79887955158, 79899599107, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207310 := by decide +kernel

def plan : Schedule 23838087654 23841404603 79887955158 79899599107 :=
  .leaf slice bounds.1

end Direct300.S6862
