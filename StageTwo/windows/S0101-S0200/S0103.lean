import Direct300.Schedule

namespace Direct300.S0103

def slice : Slice := ⟨437530260, 441688999, 1187889870, 1199845820, 11955950⟩

theorem bounds : slice.Valid ∧ slice.pages = 259922 := by decide +kernel

def plan : Schedule 437530260 441688999 1187889870 1199845820 :=
  .leaf slice bounds.1

end Direct300.S0103
