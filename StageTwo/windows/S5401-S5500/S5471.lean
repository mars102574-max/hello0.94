import Direct300.Schedule

namespace Direct300.S5471

def slice : Slice := ⟨19202289595, 19205639384, 63691221533, 63702865481, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209362 := by decide +kernel

def plan : Schedule 19202289595 19205639384 63691221533 63702865481 :=
  .leaf slice bounds.1

end Direct300.S5471
