import Direct300.Schedule

namespace Direct300.S4535

def slice : Slice := ⟨16054355642, 16057733117, 52792484889, 52804128838, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211093 := by decide +kernel

def plan : Schedule 16054355642 16057733117 52792484889 52804128838 :=
  .leaf slice bounds.1

end Direct300.S4535
