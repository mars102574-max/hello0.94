import Direct300.Schedule

namespace Direct300.S4951

def slice : Slice := ⟨17456643790, 17460008260, 57636367844, 57648011793, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210280 := by decide +kernel

def plan : Schedule 17456643790 17460008260 57636367844 57648011793 :=
  .leaf slice bounds.1

end Direct300.S4951
