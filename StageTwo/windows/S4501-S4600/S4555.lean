import Direct300.Schedule

namespace Direct300.S4555

def slice : Slice := ⟨16121898924, 16125275745, 53025363877, 53037007828, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211052 := by decide +kernel

def plan : Schedule 16121898924 16125275745 53025363877 53037007828 :=
  .leaf slice bounds.1

end Direct300.S4555
