import Direct300.Schedule

namespace Direct300.S9288

def slice : Slice := ⟨31830129067, 31833403101, 108136176416, 108147820363, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204628 := by decide +kernel

def plan : Schedule 31830129067 31833403101 108136176416 108147820363 :=
  .leaf slice bounds.1

end Direct300.S9288
