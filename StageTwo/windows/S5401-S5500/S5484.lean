import Direct300.Schedule

namespace Direct300.S5484

def slice : Slice := ⟨19245834771, 19249184213, 63842592876, 63854236825, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209341 := by decide +kernel

def plan : Schedule 19245834771 19249184213 63842592876 63854236825 :=
  .leaf slice bounds.1

end Direct300.S5484
