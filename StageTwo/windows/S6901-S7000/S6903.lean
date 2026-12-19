import Direct300.Schedule

namespace Direct300.S6903

def slice : Slice := ⟨23974065443, 23977381536, 80365357085, 80377001030, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 207256 := by decide +kernel

def plan : Schedule 23974065443 23977381536 80365357085 80377001030 :=
  .leaf slice bounds.1

end Direct300.S6903
