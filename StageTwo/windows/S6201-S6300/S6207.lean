import Direct300.Schedule

namespace Direct300.S6207

def slice : Slice := ⟨21660827366, 21664158781, 72261168295, 72272812247, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208214 := by decide +kernel

def plan : Schedule 21660827366 21664158781 72261168295 72272812247 :=
  .leaf slice bounds.1

end Direct300.S6207
