import Direct300.Schedule

namespace Direct300.S5038

def slice : Slice := ⟨17749241834, 17752603735, 58649391439, 58661035391, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210119 := by decide +kernel

def plan : Schedule 17749241834 17752603735 58649391439 58661035391 :=
  .leaf slice bounds.1

end Direct300.S5038
