import Direct300.Schedule

namespace Direct300.S2932

def slice : Slice := ⟨10590961873, 10594405782, 34125708620, 34137353629, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215245 := by decide +kernel

def plan : Schedule 10590961873 10594405782 34125708620 34137353629 :=
  .leaf slice bounds.1

end Direct300.S2932
