import Direct300.Schedule

namespace Direct300.S0655

def slice : Slice := ⟨2543166599, 2546854166, 7617050608, 7628682578, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230473 := by decide +kernel

def plan : Schedule 2543166599 2546854166 7617050608 7628682578 :=
  .leaf slice bounds.1

end Direct300.S0655
