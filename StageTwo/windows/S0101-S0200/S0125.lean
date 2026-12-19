import Direct300.Schedule

namespace Direct300.S0125

def slice : Slice := ⟨526543672, 530554561, 1445079473, 1456727986, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 250681 := by decide +kernel

def plan : Schedule 526543672 530554561 1445079473 1456727986 :=
  .leaf slice bounds.1

end Direct300.S0125
