import Direct300.Schedule

namespace Direct300.S9073

def slice : Slice := ⟨31125858792, 31129136108, 105632727292, 105644371242, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204833 := by decide +kernel

def plan : Schedule 31125858792 31129136108 105632727292 105644371242 :=
  .leaf slice bounds.1

end Direct300.S9073
