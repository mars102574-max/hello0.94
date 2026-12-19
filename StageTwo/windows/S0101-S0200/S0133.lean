import Direct300.Schedule

namespace Direct300.S0133

def slice : Slice := ⟨558585082, 562583079, 1538267582, 1549916096, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 249875 := by decide +kernel

def plan : Schedule 558585082 562583079 1538267582 1549916096 :=
  .leaf slice bounds.1

end Direct300.S0133
