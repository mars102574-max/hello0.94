import Direct300.Schedule

namespace Direct300.S9362

def slice : Slice := ⟨32072367021, 32075639945, 108997828672, 109009472622, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204558 := by decide +kernel

def plan : Schedule 32072367021 32075639945 108997828672 109009472622 :=
  .leaf slice bounds.1

end Direct300.S9362
