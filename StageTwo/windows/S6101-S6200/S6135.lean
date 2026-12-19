import Direct300.Schedule

namespace Direct300.S6135

def slice : Slice := ⟨21420903972, 21424237076, 71422803940, 71434447887, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208319 := by decide +kernel

def plan : Schedule 21420903972 21424237076 71422803940 71434447887 :=
  .leaf slice bounds.1

end Direct300.S6135
