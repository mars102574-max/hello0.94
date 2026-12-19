import Direct300.Schedule

namespace Direct300.S0963

def slice : Slice := ⟨3667953611, 3671574317, 11199697251, 11211329221, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226295 := by decide +kernel

def plan : Schedule 3667953611 3671574317 11199697251 11211329221 :=
  .leaf slice bounds.1

end Direct300.S0963
