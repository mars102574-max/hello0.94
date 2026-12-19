import Direct300.Schedule

namespace Direct300.S0165

def slice : Slice := ⟨685808424, 689762254, 1911020014, 1922668529, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 247115 := by decide +kernel

def plan : Schedule 685808424 689762254 1911020014 1922668529 :=
  .leaf slice bounds.1

end Direct300.S0165
