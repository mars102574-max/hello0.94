import Direct300.Schedule

namespace Direct300.S9217

def slice : Slice := ⟨31597634002, 31600909111, 107309456006, 107321099956, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204695 := by decide +kernel

def plan : Schedule 31597634002 31600909111 107309456006 107321099956 :=
  .leaf slice bounds.1

end Direct300.S9217
