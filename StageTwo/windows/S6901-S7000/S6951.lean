import Direct300.Schedule

namespace Direct300.S6951

def slice : Slice := ⟨24133214559, 24136529659, 80924266654, 80935910604, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207194 := by decide +kernel

def plan : Schedule 24133214559 24136529659 80924266654 80935910604 :=
  .leaf slice bounds.1

end Direct300.S6951
