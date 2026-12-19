import Direct300.Schedule

namespace Direct300.S4816

def slice : Slice := ⟨17002163864, 17005532420, 56064434673, 56076078623, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210535 := by decide +kernel

def plan : Schedule 17002163864 17005532420 56064434673 56076078623 :=
  .leaf slice bounds.1

end Direct300.S4816
