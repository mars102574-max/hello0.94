import Direct300.Schedule

namespace Direct300.S4590

def slice : Slice := ⟨16240068283, 16243443966, 53432902108, 53444546057, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210981 := by decide +kernel

def plan : Schedule 16240068283 16243443966 53432902108 53444546057 :=
  .leaf slice bounds.1

end Direct300.S4590
