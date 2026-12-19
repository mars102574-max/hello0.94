import Direct300.Schedule

namespace Direct300.S5154

def slice : Slice := ⟨18139028723, 18142387271, 60000089574, 60011733522, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209910 := by decide +kernel

def plan : Schedule 18139028723 18142387271 60000089574 60011733522 :=
  .leaf slice bounds.1

end Direct300.S5154
