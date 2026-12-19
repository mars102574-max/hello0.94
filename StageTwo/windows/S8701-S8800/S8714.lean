import Direct300.Schedule

namespace Direct300.S8714

def slice : Slice := ⟨29948289027, 29951572015, 101452549455, 101464193407, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205187 := by decide +kernel

def plan : Schedule 29948289027 29951572015 101452549455 101464193407 :=
  .leaf slice bounds.1

end Direct300.S8714
