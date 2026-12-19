import Direct300.Schedule

namespace Direct300.S9218

def slice : Slice := ⟨31600909111, 31604184205, 107321099956, 107332743908, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204694 := by decide +kernel

def plan : Schedule 31600909111 31604184205 107321099956 107332743908 :=
  .leaf slice bounds.1

end Direct300.S9218
