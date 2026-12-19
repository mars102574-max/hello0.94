import Direct300.Schedule

namespace Direct300.S7888

def slice : Slice := ⟨27230827199, 27234124259, 91834647247, 91846291196, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206067 := by decide +kernel

def plan : Schedule 27230827199 27234124259 91834647247 91846291196 :=
  .leaf slice bounds.1

end Direct300.S7888
