import Direct300.Schedule

namespace Direct300.S0077

def slice : Slice := ⟨331565929, 335611983, 885563637, 897017913, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 252879 := by decide +kernel

def plan : Schedule 331565929 335611983 885563637 897017913 :=
  .leaf slice bounds.1

end Direct300.S0077
