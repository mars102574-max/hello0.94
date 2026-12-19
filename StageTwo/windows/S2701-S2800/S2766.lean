import Direct300.Schedule

namespace Direct300.S2766

def slice : Slice := ⟨10018526941, 10021979879, 32192637054, 32204282062, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215809 := by decide +kernel

def plan : Schedule 10018526941 10021979879 32192637054 32204282062 :=
  .leaf slice bounds.1

end Direct300.S2766
