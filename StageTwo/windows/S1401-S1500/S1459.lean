import Direct300.Schedule

namespace Direct300.S1459

def slice : Slice := ⟨5446383899, 5449939068, 16972609730, 16984254739, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222199 := by decide +kernel

def plan : Schedule 5446383899 5449939068 16972609730 16984254739 :=
  .leaf slice bounds.1

end Direct300.S1459
