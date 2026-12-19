import Direct300.Schedule

namespace Direct300.S4444

def slice : Slice := ⟨15746867089, 15750247582, 51732885493, 51744529443, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211281 := by decide +kernel

def plan : Schedule 15746867089 15750247582 51732885493 51744529443 :=
  .leaf slice bounds.1

end Direct300.S4444
