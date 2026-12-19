import Direct300.Schedule

namespace Direct300.S2946

def slice : Slice := ⟨10639171813, 10642614986, 34288738751, 34300383760, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215199 := by decide +kernel

def plan : Schedule 10639171813 10642614986 34288738751 34300383760 :=
  .leaf slice bounds.1

end Direct300.S2946
