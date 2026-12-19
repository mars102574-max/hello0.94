import Direct300.Schedule

namespace Direct300.S4389

def slice : Slice := ⟨15560888111, 15564270461, 51092468276, 51104112226, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211397 := by decide +kernel

def plan : Schedule 15560888111 15564270461 51092468276 51104112226 :=
  .leaf slice bounds.1

end Direct300.S4389
