import Direct300.Schedule

namespace Direct300.S2339

def slice : Slice := ⟨8538677839, 8542157015, 27220218027, 27231863040, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217449 := by decide +kernel

def plan : Schedule 8538677839 8542157015 27220218027 27231863040 :=
  .leaf slice bounds.1

end Direct300.S2339
