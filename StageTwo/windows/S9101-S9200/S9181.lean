import Direct300.Schedule

namespace Direct300.S9181

def slice : Slice := ⟨31479719952, 31482995609, 106890273827, 106901917777, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204729 := by decide +kernel

def plan : Schedule 31479719952 31482995609 106890273827 106901917777 :=
  .leaf slice bounds.1

end Direct300.S9181
