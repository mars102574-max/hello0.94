import Direct300.Schedule

namespace Direct300.S0687

def slice : Slice := ⟨2661037314, 2664716476, 7989273638, 8000905604, 11631966⟩

theorem bounds : slice.Valid ∧ slice.pages = 229948 := by decide +kernel

def plan : Schedule 2661037314 2664716476 7989273638 8000905604 :=
  .leaf slice bounds.1

end Direct300.S0687
