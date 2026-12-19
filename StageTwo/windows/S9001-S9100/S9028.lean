import Direct300.Schedule

namespace Direct300.S9028

def slice : Slice := ⟨30978363560, 30981641573, 105108749568, 105120393517, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204876 := by decide +kernel

def plan : Schedule 30978363560 30981641573 105108749568 105120393517 :=
  .leaf slice bounds.1

end Direct300.S9028
