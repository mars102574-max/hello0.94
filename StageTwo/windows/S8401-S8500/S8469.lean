import Direct300.Schedule

namespace Direct300.S8469

def slice : Slice := ⟨29143465518, 29146752523, 98599781853, 98611425802, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205438 := by decide +kernel

def plan : Schedule 29143465518 29146752523 98599781853 98611425802 :=
  .leaf slice bounds.1

end Direct300.S8469
