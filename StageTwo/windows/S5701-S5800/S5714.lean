import Direct300.Schedule

namespace Direct300.S5714

def slice : Slice := ⟨20015514093, 20018857533, 66520701238, 66532345188, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208965 := by decide +kernel

def plan : Schedule 20015514093 20018857533 66520701238 66532345188 :=
  .leaf slice bounds.1

end Direct300.S5714
