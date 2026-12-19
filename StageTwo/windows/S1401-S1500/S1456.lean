import Direct300.Schedule

namespace Direct300.S1456

def slice : Slice := ⟨5435717715, 5439273223, 16937674703, 16949319714, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222220 := by decide +kernel

def plan : Schedule 5435717715 5439273223 16937674703 16949319714 :=
  .leaf slice bounds.1

end Direct300.S1456
