import Direct300.Schedule

namespace Direct300.S8770

def slice : Slice := ⟨30132111495, 30135393581, 102104610621, 102116254571, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205131 := by decide +kernel

def plan : Schedule 30132111495 30135393581 102104610621 102116254571 :=
  .leaf slice bounds.1

end Direct300.S8770
