import Direct300.Schedule

namespace Direct300.S8752

def slice : Slice := ⟨30073031204, 30076313579, 101895019534, 101906663484, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205149 := by decide +kernel

def plan : Schedule 30073031204 30076313579 101895019534 101906663484 :=
  .leaf slice bounds.1

end Direct300.S8752
