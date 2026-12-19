import Direct300.Schedule

namespace Direct300.S7030

def slice : Slice := ⟨24395044131, 24398357611, 81844138657, 81855782607, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207093 := by decide +kernel

def plan : Schedule 24395044131 24398357611 81844138657 81855782607 :=
  .leaf slice bounds.1

end Direct300.S7030
