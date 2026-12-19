import Direct300.Schedule

namespace Direct300.S0713

def slice : Slice := ⟨2756613487, 2760286131, 8291704846, 8303336817, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229541 := by decide +kernel

def plan : Schedule 2756613487 2760286131 8291704846 8303336817 :=
  .leaf slice bounds.1

end Direct300.S0713
