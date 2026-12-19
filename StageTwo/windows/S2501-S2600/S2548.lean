import Direct300.Schedule

namespace Direct300.S2548

def slice : Slice := ⟨9264405912, 9267871647, 29654025000, 29665670009, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216609 := by decide +kernel

def plan : Schedule 9264405912 9267871647 29654025000 29665670009 :=
  .leaf slice bounds.1

end Direct300.S2548
