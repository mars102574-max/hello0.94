import Direct300.Schedule

namespace Direct300.S1455

def slice : Slice := ⟨5432162094, 5435717715, 16926029693, 16937674703, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222227 := by decide +kernel

def plan : Schedule 5432162094 5435717715 16926029693 16937674703 :=
  .leaf slice bounds.1

end Direct300.S1455
