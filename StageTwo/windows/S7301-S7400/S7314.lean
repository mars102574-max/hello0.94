import Direct300.Schedule

namespace Direct300.S7314

def slice : Slice := ⟨25335265015, 25338572830, 85151020288, 85162664238, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206739 := by decide +kernel

def plan : Schedule 25335265015 25338572830 85151020288 85162664238 :=
  .leaf slice bounds.1

end Direct300.S7314
