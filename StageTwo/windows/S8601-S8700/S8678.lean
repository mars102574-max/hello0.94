import Direct300.Schedule

namespace Direct300.S8678

def slice : Slice := ⟨29830090719, 29833374289, 101033367277, 101045011226, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205224 := by decide +kernel

def plan : Schedule 29830090719 29833374289 101033367277 101045011226 :=
  .leaf slice bounds.1

end Direct300.S8678
