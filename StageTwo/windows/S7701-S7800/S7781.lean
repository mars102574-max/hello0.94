import Direct300.Schedule

namespace Direct300.S7781

def slice : Slice := ⟨26877937355, 26881236354, 90588744661, 90600388611, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206188 := by decide +kernel

def plan : Schedule 26877937355 26881236354 90588744661 90600388611 :=
  .leaf slice bounds.1

end Direct300.S7781
