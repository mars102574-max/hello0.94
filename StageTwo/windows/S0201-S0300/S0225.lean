import Direct300.Schedule

namespace Direct300.S0225

def slice : Slice := ⟨921229699, 925125569, 2610295165, 2621955430, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 243492 := by decide +kernel

def plan : Schedule 921229699 925125569 2610295165 2621955430 :=
  .leaf slice bounds.1

end Direct300.S0225
