import Direct300.Schedule

namespace Direct300.S7466

def slice : Slice := ⟨25837830438, 25841135318, 86920900597, 86932544546, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206555 := by decide +kernel

def plan : Schedule 25837830438 25841135318 86920900597 86932544546 :=
  .leaf slice bounds.1

end Direct300.S7466
