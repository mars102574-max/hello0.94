import Direct300.Schedule

namespace Direct300.S6233

def slice : Slice := ⟨21747436566, 21750767375, 72563910981, 72575554931, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208176 := by decide +kernel

def plan : Schedule 21747436566 21750767375 72563910981 72575554931 :=
  .leaf slice bounds.1

end Direct300.S6233
