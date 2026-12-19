import Direct300.Schedule

namespace Direct300.S8972

def slice : Slice := ⟨30794769967, 30798048853, 104456688403, 104468332350, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204931 := by decide +kernel

def plan : Schedule 30794769967 30798048853 104456688403 104468332350 :=
  .leaf slice bounds.1

end Direct300.S8972
