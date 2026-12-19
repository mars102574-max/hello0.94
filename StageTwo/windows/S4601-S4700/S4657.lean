import Direct300.Schedule

namespace Direct300.S4657

def slice : Slice := ⟨16466167845, 16469541376, 54213046718, 54224690666, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210846 := by decide +kernel

def plan : Schedule 16466167845 16469541376 54213046718 54224690666 :=
  .leaf slice bounds.1

end Direct300.S4657
