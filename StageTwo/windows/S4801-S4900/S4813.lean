import Direct300.Schedule

namespace Direct300.S4813

def slice : Slice := ⟨16992058011, 16995426659, 56029502824, 56041146772, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210541 := by decide +kernel

def plan : Schedule 16992058011 16995426659 56029502824 56041146772 :=
  .leaf slice bounds.1

end Direct300.S4813
