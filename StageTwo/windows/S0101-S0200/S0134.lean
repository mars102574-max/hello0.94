import Direct300.Schedule

namespace Direct300.S0134

def slice : Slice := ⟨562583079, 566579524, 1549916096, 1561564608, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 249778 := by decide +kernel

def plan : Schedule 562583079 566579524 1549916096 1561564608 :=
  .leaf slice bounds.1

end Direct300.S0134
