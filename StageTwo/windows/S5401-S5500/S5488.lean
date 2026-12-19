import Direct300.Schedule

namespace Direct300.S5488

def slice : Slice := ⟨19259232379, 19262581714, 63889168674, 63900812623, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209334 := by decide +kernel

def plan : Schedule 19259232379 19262581714 63889168674 63900812623 :=
  .leaf slice bounds.1

end Direct300.S5488
