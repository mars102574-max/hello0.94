import Direct300.Schedule

namespace Direct300.S0924

def slice : Slice := ⟨3526605929, 3530233694, 10746050434, 10757682404, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226736 := by decide +kernel

def plan : Schedule 3526605929 3530233694 10746050434 10757682404 :=
  .leaf slice bounds.1

end Direct300.S0924
