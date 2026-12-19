import Direct300.Schedule

namespace Direct300.S5248

def slice : Slice := ⟨18454608291, 18457964182, 61094620817, 61106264765, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209744 := by decide +kernel

def plan : Schedule 18454608291 18457964182 61094620817 61106264765 :=
  .leaf slice bounds.1

end Direct300.S5248
