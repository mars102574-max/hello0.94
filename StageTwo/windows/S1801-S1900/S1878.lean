import Direct300.Schedule

namespace Direct300.S1878

def slice : Slice := ⟨6927026447, 6930540567, 21851868683, 21863513692, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219633 := by decide +kernel

def plan : Schedule 6927026447 6930540567 21851868683 21863513692 :=
  .leaf slice bounds.1

end Direct300.S1878
