import Direct300.Schedule

namespace Direct300.S5453

def slice : Slice := ⟨19141988807, 19145339079, 63481630443, 63493274394, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209392 := by decide +kernel

def plan : Schedule 19141988807 19145339079 63481630443 63493274394 :=
  .leaf slice bounds.1

end Direct300.S5453
