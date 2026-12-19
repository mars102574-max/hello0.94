import Direct300.Schedule

namespace Direct300.S6206

def slice : Slice := ⟨21657495929, 21660827366, 72249524347, 72261168295, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208215 := by decide +kernel

def plan : Schedule 21657495929 21660827366 72249524347 72261168295 :=
  .leaf slice bounds.1

end Direct300.S6206
