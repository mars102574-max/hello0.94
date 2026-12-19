import Direct300.Schedule

namespace Direct300.S4402

def slice : Slice := ⟨15604856006, 15608237915, 51243839618, 51255483570, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211370 := by decide +kernel

def plan : Schedule 15604856006 15608237915 51243839618 51255483570 :=
  .leaf slice bounds.1

end Direct300.S4402
