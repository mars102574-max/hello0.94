import Direct300.Schedule

namespace Direct300.S4658

def slice : Slice := ⟨16469541376, 16472914875, 54224690666, 54236334615, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210844 := by decide +kernel

def plan : Schedule 16469541376 16472914875 54224690666 54236334615 :=
  .leaf slice bounds.1

end Direct300.S4658
