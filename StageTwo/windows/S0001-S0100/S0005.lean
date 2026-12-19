import Direct300.Schedule

namespace Direct300.S0005

def slice : Slice := ⟨21547278, 27000000, 48175189, 61335722, 13160533⟩

theorem bounds : slice.Valid ∧ slice.pages = 340796 := by decide +kernel

def plan : Schedule 21547278 27000000 48175189 61335722 :=
  .leaf slice bounds.1

end Direct300.S0005
