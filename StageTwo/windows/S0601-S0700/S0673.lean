import Direct300.Schedule

namespace Direct300.S0673

def slice : Slice := ⟨2609501954, 2613184740, 7826426060, 7838058030, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230175 := by decide +kernel

def plan : Schedule 2609501954 2613184740 7826426060 7838058030 :=
  .leaf slice bounds.1

end Direct300.S0673
