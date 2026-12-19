import Direct300.Schedule

namespace Direct300.S2852

def slice : Slice := ⟨10315276660, 10318724849, 33194107864, 33205752873, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215512 := by decide +kernel

def plan : Schedule 10315276660 10318724849 33194107864 33205752873 :=
  .leaf slice bounds.1

end Direct300.S2852
