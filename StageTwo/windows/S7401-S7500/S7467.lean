import Direct300.Schedule

namespace Direct300.S7467

def slice : Slice := ⟨25841135318, 25844440179, 86932544546, 86944188497, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206554 := by decide +kernel

def plan : Schedule 25841135318 25844440179 86932544546 86944188497 :=
  .leaf slice bounds.1

end Direct300.S7467
