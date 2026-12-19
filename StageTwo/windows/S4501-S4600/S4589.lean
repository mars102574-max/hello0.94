import Direct300.Schedule

namespace Direct300.S4589

def slice : Slice := ⟨16236692567, 16240068283, 53421258156, 53432902108, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210983 := by decide +kernel

def plan : Schedule 16236692567 16240068283 53421258156 53432902108 :=
  .leaf slice bounds.1

end Direct300.S4589
