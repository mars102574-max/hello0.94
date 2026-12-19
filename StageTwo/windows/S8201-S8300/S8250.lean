import Direct300.Schedule

namespace Direct300.S8250

def slice : Slice := ⟨28423206386, 28426497091, 96049756931, 96061400883, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205670 := by decide +kernel

def plan : Schedule 28423206386 28426497091 96049756931 96061400883 :=
  .leaf slice bounds.1

end Direct300.S8250
