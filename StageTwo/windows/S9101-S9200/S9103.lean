import Direct300.Schedule

namespace Direct300.S9103

def slice : Slice := ⟨31224171546, 31227448399, 105982045774, 105993689724, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204804 := by decide +kernel

def plan : Schedule 31224171546 31227448399 105982045774 105993689724 :=
  .leaf slice bounds.1

end Direct300.S9103
