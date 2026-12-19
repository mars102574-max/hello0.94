import Direct300.Schedule

namespace Direct300.S5682

def slice : Slice := ⟨19908510503, 19911854762, 66148094858, 66159738805, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209017 := by decide +kernel

def plan : Schedule 19908510503 19911854762 66148094858 66159738805 :=
  .leaf slice bounds.1

end Direct300.S5682
