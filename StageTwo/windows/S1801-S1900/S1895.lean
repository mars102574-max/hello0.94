import Direct300.Schedule

namespace Direct300.S1895

def slice : Slice := ⟨6986754885, 6990267557, 22049833844, 22061478853, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219542 := by decide +kernel

def plan : Schedule 6986754885 6990267557 22049833844 22061478853 :=
  .leaf slice bounds.1

end Direct300.S1895
