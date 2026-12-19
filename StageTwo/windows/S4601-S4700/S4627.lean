import Direct300.Schedule

namespace Direct300.S4627

def slice : Slice := ⟨16364947058, 16368321548, 53863728237, 53875372183, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210906 := by decide +kernel

def plan : Schedule 16364947058 16368321548 53863728237 53875372183 :=
  .leaf slice bounds.1

end Direct300.S4627
