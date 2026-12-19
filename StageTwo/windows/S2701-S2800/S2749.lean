import Direct300.Schedule

namespace Direct300.S2749

def slice : Slice := ⟨9959818379, 9963272276, 31994671892, 32006316905, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 215869 := by decide +kernel

def plan : Schedule 9959818379 9963272276 31994671892 32006316905 :=
  .leaf slice bounds.1

end Direct300.S2749
