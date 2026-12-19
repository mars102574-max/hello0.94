import Direct300.Schedule

namespace Direct300.S0161

def slice : Slice := ⟨669980703, 673939511, 1864425961, 1876074475, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247426 := by decide +kernel

def plan : Schedule 669980703 673939511 1864425961 1876074475 :=
  .leaf slice bounds.1

end Direct300.S0161
