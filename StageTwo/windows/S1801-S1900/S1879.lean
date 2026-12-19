import Direct300.Schedule

namespace Direct300.S1879

def slice : Slice := ⟨6930540567, 6934054601, 21863513692, 21875158699, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219628 := by decide +kernel

def plan : Schedule 6930540567 6934054601 21863513692 21875158699 :=
  .leaf slice bounds.1

end Direct300.S1879
