import Direct300.Schedule

namespace Direct300.S8948

def slice : Slice := ⟨30716071997, 30719351259, 104177233618, 104188877567, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204954 := by decide +kernel

def plan : Schedule 30716071997 30719351259 104177233618 104188877567 :=
  .leaf slice bounds.1

end Direct300.S8948
