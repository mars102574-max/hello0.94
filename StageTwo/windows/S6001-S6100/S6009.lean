import Direct300.Schedule

namespace Direct300.S6009

def slice : Slice := ⟨21000742335, 21004078450, 69955666314, 69967310261, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208508 := by decide +kernel

def plan : Schedule 21000742335 21004078450 69955666314 69967310261 :=
  .leaf slice bounds.1

end Direct300.S6009
