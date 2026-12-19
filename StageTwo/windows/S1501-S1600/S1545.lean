import Direct300.Schedule

namespace Direct300.S1545

def slice : Slice := ⟨5751724963, 5755270738, 17974080541, 17985725552, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221611 := by decide +kernel

def plan : Schedule 5751724963 5755270738 17974080541 17985725552 :=
  .leaf slice bounds.1

end Direct300.S1545
