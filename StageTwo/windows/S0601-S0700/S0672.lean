import Direct300.Schedule

namespace Direct300.S0672

def slice : Slice := ⟨2605818906, 2609501954, 7814794090, 7826426060, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230191 := by decide +kernel

def plan : Schedule 2605818906 2609501954 7814794090 7826426060 :=
  .leaf slice bounds.1

end Direct300.S0672
