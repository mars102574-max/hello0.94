import Direct300.Schedule

namespace Direct300.S0608

def slice : Slice := ⟨2369538505, 2373239266, 7070348036, 7081980008, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 231298 := by decide +kernel

def plan : Schedule 2369538505 2373239266 7070348036 7081980008 :=
  .leaf slice bounds.1

end Direct300.S0608
