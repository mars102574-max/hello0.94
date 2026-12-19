import Direct300.Schedule

namespace Direct300.S7845

def slice : Slice := ⟨27089036581, 27092334416, 91333957424, 91345601371, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206115 := by decide +kernel

def plan : Schedule 27089036581 27092334416 91333957424 91345601371 :=
  .leaf slice bounds.1

end Direct300.S7845
