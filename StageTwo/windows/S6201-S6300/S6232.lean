import Direct300.Schedule

namespace Direct300.S6232

def slice : Slice := ⟨21744105733, 21747436566, 72552267030, 72563910981, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208178 := by decide +kernel

def plan : Schedule 21744105733 21747436566 72552267030 72563910981 :=
  .leaf slice bounds.1

end Direct300.S6232
