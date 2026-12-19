import Direct300.Schedule

namespace Direct300.S8858

def slice : Slice := ⟨30420873891, 30424154573, 103129278170, 103140922119, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205043 := by decide +kernel

def plan : Schedule 30420873891 30424154573 103129278170 103140922119 :=
  .leaf slice bounds.1

end Direct300.S8858
