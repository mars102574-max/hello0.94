import Direct300.Schedule

namespace Direct300.S2846

def slice : Slice := ⟨10294586384, 10298034899, 33124237809, 33135882817, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215533 := by decide +kernel

def plan : Schedule 10294586384 10298034899 33124237809 33135882817 :=
  .leaf slice bounds.1

end Direct300.S2846
