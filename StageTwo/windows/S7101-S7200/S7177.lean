import Direct300.Schedule

namespace Direct300.S7177

def slice : Slice := ⟨24881908568, 24885219085, 83555799219, 83567443168, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206908 := by decide +kernel

def plan : Schedule 24881908568 24885219085 83555799219 83567443168 :=
  .leaf slice bounds.1

end Direct300.S7177
