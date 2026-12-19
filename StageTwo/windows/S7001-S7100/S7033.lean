import Direct300.Schedule

namespace Direct300.S7033

def slice : Slice := ⟨24404984509, 24408297928, 81879070505, 81890714456, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207089 := by decide +kernel

def plan : Schedule 24404984509 24408297928 81879070505 81890714456 :=
  .leaf slice bounds.1

end Direct300.S7033
