import Direct300.Schedule

namespace Direct300.S2122

def slice : Slice := ⟨7782046074, 7785540664, 24693250983, 24704895990, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218412 := by decide +kernel

def plan : Schedule 7782046074 7785540664 24693250983 24704895990 :=
  .leaf slice bounds.1

end Direct300.S2122
