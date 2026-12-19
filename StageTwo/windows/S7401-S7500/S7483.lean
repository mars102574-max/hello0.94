import Direct300.Schedule

namespace Direct300.S7483

def slice : Slice := ⟨25894010801, 25897315357, 87118847738, 87130491689, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206535 := by decide +kernel

def plan : Schedule 25894010801 25897315357 87118847738 87130491689 :=
  .leaf slice bounds.1

end Direct300.S7483
