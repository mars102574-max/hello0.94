import Direct300.Schedule

namespace Direct300.S6275

def slice : Slice := ⟨21887310599, 21890640436, 73052956857, 73064600805, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208115 := by decide +kernel

def plan : Schedule 21887310599 21890640436 73052956857 73064600805 :=
  .leaf slice bounds.1

end Direct300.S6275
