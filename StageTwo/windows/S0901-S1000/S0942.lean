import Direct300.Schedule

namespace Direct300.S0942

def slice : Slice := ⟨3591877566, 3595502034, 10955425887, 10967057859, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226530 := by decide +kernel

def plan : Schedule 3591877566 3595502034 10955425887 10967057859 :=
  .leaf slice bounds.1

end Direct300.S0942
