import Direct300.Schedule

namespace Direct300.S1465

def slice : Slice := ⟨5467713226, 5471267720, 17042479789, 17054124798, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222156 := by decide +kernel

def plan : Schedule 5467713226 5471267720 17042479789 17054124798 :=
  .leaf slice bounds.1

end Direct300.S1465
