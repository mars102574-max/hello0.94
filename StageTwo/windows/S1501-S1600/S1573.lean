import Direct300.Schedule

namespace Direct300.S1573

def slice : Slice := ⟨5850966874, 5854509712, 18300140806, 18311785815, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221428 := by decide +kernel

def plan : Schedule 5850966874 5854509712 18300140806 18311785815 :=
  .leaf slice bounds.1

end Direct300.S1573
