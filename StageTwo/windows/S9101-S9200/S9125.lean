import Direct300.Schedule

namespace Direct300.S9125

def slice : Slice := ⟨31296258752, 31299535267, 106238212660, 106249856611, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204783 := by decide +kernel

def plan : Schedule 31296258752 31299535267 106238212660 106249856611 :=
  .leaf slice bounds.1

end Direct300.S9125
