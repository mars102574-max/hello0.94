import Direct300.Schedule

namespace Direct300.S2982

def slice : Slice := ⟨10763093162, 10766534460, 34707959091, 34719604099, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215082 := by decide +kernel

def plan : Schedule 10763093162 10766534460 34707959091 34719604099 :=
  .leaf slice bounds.1

end Direct300.S2982
