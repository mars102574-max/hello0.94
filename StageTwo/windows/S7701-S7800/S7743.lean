import Direct300.Schedule

namespace Direct300.S7743

def slice : Slice := ⟨26752561846, 26755861541, 90146274582, 90157918534, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206231 := by decide +kernel

def plan : Schedule 26752561846 26755861541 90146274582 90157918534 :=
  .leaf slice bounds.1

end Direct300.S7743
