import Direct300.Schedule

namespace Direct300.S0943

def slice : Slice := ⟨3595502034, 3599126320, 10967057859, 10978689828, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226518 := by decide +kernel

def plan : Schedule 3595502034 3599126320 10967057859 10978689828 :=
  .leaf slice bounds.1

end Direct300.S0943
