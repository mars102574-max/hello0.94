import Direct300.Schedule

namespace Direct300.S1873

def slice : Slice := ⟨6909454561, 6912969109, 21793643636, 21805288643, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219660 := by decide +kernel

def plan : Schedule 6909454561 6912969109 21793643636 21805288643 :=
  .leaf slice bounds.1

end Direct300.S1873
