import Direct300.Schedule

namespace Direct300.S9039

def slice : Slice := ⟨31014420850, 31017698692, 105236833013, 105248476961, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204866 := by decide +kernel

def plan : Schedule 31014420850 31017698692 105236833013 105248476961 :=
  .leaf slice bounds.1

end Direct300.S9039
