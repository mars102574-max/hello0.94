import Direct300.Schedule

namespace Direct300.S4817

def slice : Slice := ⟨17005532420, 17008900945, 56076078623, 56087722571, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210533 := by decide +kernel

def plan : Schedule 17005532420 17008900945 56076078623 56087722571 :=
  .leaf slice bounds.1

end Direct300.S4817
