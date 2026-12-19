import Direct300.Schedule

namespace Direct300.S8312

def slice : Slice := ⟨28627197755, 28630487401, 96771681796, 96783325744, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205603 := by decide +kernel

def plan : Schedule 28627197755 28630487401 96771681796 96783325744 :=
  .leaf slice bounds.1

end Direct300.S8312
