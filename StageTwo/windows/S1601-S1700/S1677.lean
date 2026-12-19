import Direct300.Schedule

namespace Direct300.S1677

def slice : Slice := ⟨6218878731, 6222411142, 19511221787, 19522866796, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220776 := by decide +kernel

def plan : Schedule 6218878731 6222411142 19511221787 19522866796 :=
  .leaf slice bounds.1

end Direct300.S1677
