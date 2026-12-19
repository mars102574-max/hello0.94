import Direct300.Schedule

namespace Direct300.S5470

def slice : Slice := ⟨19198939779, 19202289595, 63679577583, 63691221533, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209364 := by decide +kernel

def plan : Schedule 19198939779 19202289595 63679577583 63691221533 :=
  .leaf slice bounds.1

end Direct300.S5470
