import Direct300.Schedule

namespace Direct300.S2091

def slice : Slice := ⟨7673676401, 7677173333, 24332255691, 24343900701, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218559 := by decide +kernel

def plan : Schedule 7673676401 7677173333 24332255691 24343900701 :=
  .leaf slice bounds.1

end Direct300.S2091
