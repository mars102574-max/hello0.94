import Direct300.Schedule

namespace Direct300.S1719

def slice : Slice := ⟨6367157346, 6370685744, 20000312182, 20011957191, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220525 := by decide +kernel

def plan : Schedule 6367157346 6370685744 20000312182 20011957191 :=
  .leaf slice bounds.1

end Direct300.S1719
