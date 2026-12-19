import Direct300.Schedule

namespace Direct300.S2983

def slice : Slice := ⟨10766534460, 10769975707, 34719604099, 34731249111, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215078 := by decide +kernel

def plan : Schedule 10766534460 10769975707 34719604099 34731249111 :=
  .leaf slice bounds.1

end Direct300.S2983
