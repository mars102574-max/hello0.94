import Direct300.Schedule

namespace Direct300.S5363

def slice : Slice := ⟨18840353737, 18843706447, 62433674999, 62445318948, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209545 := by decide +kernel

def plan : Schedule 18840353737 18843706447 62433674999 62445318948 :=
  .leaf slice bounds.1

end Direct300.S5363
