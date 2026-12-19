import Direct300.Schedule

namespace Direct300.S0184

def slice : Slice := ⟨760729392, 764661263, 2132341773, 2143990288, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 245742 := by decide +kernel

def plan : Schedule 760729392 764661263 2132341773 2143990288 :=
  .leaf slice bounds.1

end Direct300.S0184
