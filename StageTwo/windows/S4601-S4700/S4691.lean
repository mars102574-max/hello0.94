import Direct300.Schedule

namespace Direct300.S4691

def slice : Slice := ⟨16580850073, 16584222525, 54608940998, 54620584947, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210779 := by decide +kernel

def plan : Schedule 16580850073 16584222525 54608940998 54620584947 :=
  .leaf slice bounds.1

end Direct300.S4691
