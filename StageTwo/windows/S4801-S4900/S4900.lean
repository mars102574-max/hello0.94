import Direct300.Schedule

namespace Direct300.S4900

def slice : Slice := ⟨17285016131, 17288382130, 57042526422, 57054170371, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210375 := by decide +kernel

def plan : Schedule 17285016131 17288382130 57042526422 57054170371 :=
  .leaf slice bounds.1

end Direct300.S4900
