import Direct300.Schedule

namespace Direct300.S5033

def slice : Slice := ⟨17732431893, 17735793940, 58591171692, 58602815642, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210128 := by decide +kernel

def plan : Schedule 17732431893 17735793940 58591171692 58602815642 :=
  .leaf slice bounds.1

end Direct300.S5033
