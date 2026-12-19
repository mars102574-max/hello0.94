import Direct300.Schedule

namespace Direct300.S9080

def slice : Slice := ⟨31148799677, 31152076885, 105714234936, 105725878888, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204826 := by decide +kernel

def plan : Schedule 31148799677 31152076885 105714234936 105725878888 :=
  .leaf slice bounds.1

end Direct300.S9080
