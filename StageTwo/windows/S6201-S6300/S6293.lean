import Direct300.Schedule

namespace Direct300.S6293

def slice : Slice := ⟨21947244145, 21950573568, 73262547946, 73274191895, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208089 := by decide +kernel

def plan : Schedule 21947244145 21950573568 73262547946 73274191895 :=
  .leaf slice bounds.1

end Direct300.S6293
