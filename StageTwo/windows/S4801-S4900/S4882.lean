import Direct300.Schedule

namespace Direct300.S4882

def slice : Slice := ⟨17224422981, 17227789524, 56832935334, 56844579283, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210409 := by decide +kernel

def plan : Schedule 17224422981 17227789524 56832935334 56844579283 :=
  .leaf slice bounds.1

end Direct300.S4882
