import Direct300.Schedule

namespace Direct300.S0712

def slice : Slice := ⟨2752940597, 2756613487, 8280072875, 8291704846, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229556 := by decide +kernel

def plan : Schedule 2752940597 2756613487 8280072875 8291704846 :=
  .leaf slice bounds.1

end Direct300.S0712
