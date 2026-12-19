import Direct300.Schedule

namespace Direct300.S9262

def slice : Slice := ⟨31744998879, 31748273306, 107833433730, 107845077681, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204652 := by decide +kernel

def plan : Schedule 31744998879 31748273306 107833433730 107845077681 :=
  .leaf slice bounds.1

end Direct300.S9262
