import Direct300.Schedule

namespace Direct300.S4924

def slice : Slice := ⟨17365791805, 17369157083, 57321981207, 57333625158, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210330 := by decide +kernel

def plan : Schedule 17365791805 17369157083 57321981207 57333625158 :=
  .leaf slice bounds.1

end Direct300.S4924
