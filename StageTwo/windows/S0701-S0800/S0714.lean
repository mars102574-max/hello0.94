import Direct300.Schedule

namespace Direct300.S0714

def slice : Slice := ⟨2760286131, 2763958529, 8303336817, 8314968786, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229525 := by decide +kernel

def plan : Schedule 2760286131 2763958529 8303336817 8314968786 :=
  .leaf slice bounds.1

end Direct300.S0714
