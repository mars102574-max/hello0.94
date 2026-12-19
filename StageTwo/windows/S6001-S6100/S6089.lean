import Direct300.Schedule

namespace Direct300.S6089

def slice : Slice := ⟨21267555551, 21270889746, 70887182268, 70898826214, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208388 := by decide +kernel

def plan : Schedule 21267555551 21270889746 70887182268 70898826214 :=
  .leaf slice bounds.1

end Direct300.S6089
