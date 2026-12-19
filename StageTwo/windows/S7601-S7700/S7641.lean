import Direct300.Schedule

namespace Direct300.S7641

def slice : Slice := ⟨26415896129, 26419197709, 88958591744, 88970235692, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206349 := by decide +kernel

def plan : Schedule 26415896129 26419197709 88958591744 88970235692 :=
  .leaf slice bounds.1

end Direct300.S7641
