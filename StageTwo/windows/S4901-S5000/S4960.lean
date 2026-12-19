import Direct300.Schedule

namespace Direct300.S4960

def slice : Slice := ⟨17486922947, 17490287149, 57741163387, 57752807336, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210263 := by decide +kernel

def plan : Schedule 17486922947 17490287149 57741163387 57752807336 :=
  .leaf slice bounds.1

end Direct300.S4960
