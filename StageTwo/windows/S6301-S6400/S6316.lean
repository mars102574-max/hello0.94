import Direct300.Schedule

namespace Direct300.S6316

def slice : Slice := ⟨22023815064, 22027143959, 73530358782, 73542002731, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208056 := by decide +kernel

def plan : Schedule 22023815064 22027143959 73530358782 73542002731 :=
  .leaf slice bounds.1

end Direct300.S6316
