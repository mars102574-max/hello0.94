import Direct300.Schedule

namespace Direct300.S4532

def slice : Slice := ⟨16044223020, 16047600593, 52757553043, 52769196990, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211099 := by decide +kernel

def plan : Schedule 16044223020 16047600593 52757553043 52769196990 :=
  .leaf slice bounds.1

end Direct300.S4532
