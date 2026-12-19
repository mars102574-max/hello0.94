import Direct300.Schedule

namespace Direct300.S0891

def slice : Slice := ⟨3406784423, 3410418420, 10362195440, 10373827409, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227125 := by decide +kernel

def plan : Schedule 3406784423 3410418420 10362195440 10373827409 :=
  .leaf slice bounds.1

end Direct300.S0891
