import Direct300.Schedule

namespace Direct300.S7815

def slice : Slice := ⟨26990093088, 26993391468, 90984638938, 90996282890, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206149 := by decide +kernel

def plan : Schedule 26990093088 26993391468 90984638938 90996282890 :=
  .leaf slice bounds.1

end Direct300.S7815
