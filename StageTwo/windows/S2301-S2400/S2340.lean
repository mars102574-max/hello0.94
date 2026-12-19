import Direct300.Schedule

namespace Direct300.S2340

def slice : Slice := ⟨8542157015, 8545636123, 27231863040, 27243508048, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217445 := by decide +kernel

def plan : Schedule 8542157015 8545636123 27231863040 27243508048 :=
  .leaf slice bounds.1

end Direct300.S2340
