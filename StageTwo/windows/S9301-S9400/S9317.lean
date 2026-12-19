import Direct300.Schedule

namespace Direct300.S9317

def slice : Slice := ⟨31925069951, 31928343549, 108473850947, 108485494896, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204600 := by decide +kernel

def plan : Schedule 31925069951 31928343549 108473850947 108485494896 :=
  .leaf slice bounds.1

end Direct300.S9317
