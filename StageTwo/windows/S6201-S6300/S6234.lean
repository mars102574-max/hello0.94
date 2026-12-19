import Direct300.Schedule

namespace Direct300.S6234

def slice : Slice := ⟨21750767375, 21754098161, 72575554931, 72587198880, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208175 := by decide +kernel

def plan : Schedule 21750767375 21754098161 72575554931 72587198880 :=
  .leaf slice bounds.1

end Direct300.S6234
