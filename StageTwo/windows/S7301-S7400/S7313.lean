import Direct300.Schedule

namespace Direct300.S7313

def slice : Slice := ⟨25331957181, 25335265015, 85139376339, 85151020288, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206740 := by decide +kernel

def plan : Schedule 25331957181 25335265015 85139376339 85151020288 :=
  .leaf slice bounds.1

end Direct300.S7313
