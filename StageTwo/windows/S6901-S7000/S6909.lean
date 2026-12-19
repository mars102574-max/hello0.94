import Direct300.Schedule

namespace Direct300.S6909

def slice : Slice := ⟨23993961694, 23997277664, 80435220778, 80446864730, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207249 := by decide +kernel

def plan : Schedule 23993961694 23997277664 80435220778 80446864730 :=
  .leaf slice bounds.1

end Direct300.S6909
